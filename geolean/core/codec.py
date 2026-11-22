"""Bounded JSON and canonical content identities. No scientific claims are inferred."""
import hashlib,json
from .budget import Limits
from .errors import require,VerificationError
DOMAIN=b'geolean-core/0.2\0'
def _integer(token):
    require(token!='-0','NONCANONICAL_INTEGER')
    require(len(token)<=20,'INTEGER_LIMIT')
    n=int(token);require(-(2**63)<=n<2**63,'INTEGER_LIMIT');return n
def _float(_):raise VerificationError('FLOAT_TOKEN','Use canonical rational strings for mathematical values')
def _pairs(pairs):
    result={}
    for k,v in pairs:
        require(k not in result,'DUPLICATE_KEY',k[:128]);result[k]=v
    return result
def validate_value(value,limits=None):
    limits=limits or Limits();stack=[(value,0)];nodes=0
    while stack:
        v,depth=stack.pop();nodes+=1
        require(nodes<=limits.nodes and depth<=limits.depth,'RESOURCE_LIMIT')
        if v is None or type(v) is bool:continue
        if type(v) is int:require(-(2**63)<=v<2**63,'INTEGER_LIMIT')
        elif type(v) is float:_float(v)
        elif type(v) is str:
            require(len(v)<=limits.string_chars,'STRING_LIMIT')
            require(all(32<=ord(ch)<=126 for ch in v),'NONASCII_SEMANTIC_STRING')
        elif type(v) is list:
            require(depth<limits.depth,'DEPTH_LIMIT')
            stack.extend((x,depth+1) for x in v)
        elif type(v) is dict:
            require(depth<limits.depth,'DEPTH_LIMIT')
            require(all(type(k) is str for k in v),'KEY_TYPE')
            stack.extend((x,depth+1) for x in v.values());stack.extend((k,depth+1) for k in v)
        else:raise VerificationError('VALUE_TYPE',f'Unsupported Python value type: {type(v).__name__}')
    return value

def decode(raw,limits=None):
    limits=limits or Limits();require(type(raw) is bytes,'BYTE_INPUT_REQUIRED')
    require(len(raw)<=limits.bytes,'BYTE_LIMIT')
    try:source=raw.decode('utf-8',errors='strict')
    except UnicodeError as e:raise VerificationError('UTF8_ERROR') from e
    require(not source.startswith('\ufeff'),'BOM_FORBIDDEN')
    depth=0;quoted=False;escaped=False
    for ch in source:
        if quoted:
            if escaped:escaped=False
            elif ch=='\\':escaped=True
            elif ch=='"':quoted=False
        elif ch=='"':quoted=True
        elif ch in '[{':depth+=1;require(depth<=limits.depth,'DEPTH_LIMIT')
        elif ch in ']}':depth-=1
    try:value=json.loads(source,object_pairs_hook=_pairs,parse_int=_integer,parse_float=_float,parse_constant=_float)
    except VerificationError:raise
    except (ValueError,RecursionError) as e:raise VerificationError('JSON_SYNTAX') from e
    return validate_value(value,limits)

def canonical(value,limits=None):
    limits=limits or Limits();validate_value(value,limits)
    raw=json.dumps(value,sort_keys=True,separators=(',',':'),ensure_ascii=True,allow_nan=False).encode('ascii')
    require(len(raw)<=limits.bytes,'BYTE_LIMIT');return raw

def digest(value,limits=None):return 'sha256:'+hashlib.sha256(DOMAIN+canonical(value,limits)).hexdigest()
def raw_digest(raw):return 'sha256:'+hashlib.sha256(raw).hexdigest()
def read_limited(stream,limits=None):
    limits=limits or Limits();return decode(stream.read(limits.bytes+1),limits)
def ingress(value,limits=None):
    """Python objects take exactly the same validation route as file bytes."""
    return decode(value if type(value) is bytes else canonical(value,limits),limits)
