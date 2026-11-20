"""Render compositional Lean grammar witnesses for original ASCII JSON.

Adapted from SciCert's scicert/core/wire_document_native.py in the pinned
upstream revision recorded in provenance/source.json.
"""

import json
import re

from .codec import decode
from .errors import require

MODULE = "GeoLean.Wire.DocumentAssembly"
_STRING = re.compile(r'"(?:[^"\\]|\\.)*"')
_ATOM = re.compile(r'\\u[0-9a-fA-F]{4}|\\.|[^\\]')
_INTEGER = re.compile(r'-?[0-9]+')
_SPACE = re.compile(r'[ \n\r\t]*')
_LITERALS = {"t": "true", "f": "false", "n": "null"}
_PIECE_LENGTH = 64


def render_document(name, raw, *, limits=None, source_limit=262_144,
                    piece_length=_PIECE_LENGTH, noncomputable=False):
    """Return a Lean declaration block for nameBytes, nameValue and nameValid.

    Import MODULE at the top of the generated file. Each token proof checks
    its original spelling and the derived value. The ByteDocument theorem
    combines these proofs with the original delimiters and whitespace.
    """
    require(type(name) is str and re.fullmatch(r"[a-zA-Z][a-zA-Z0-9]*", name),
            "WIRE_GRAMMAR_BINDING")
    require(type(raw) is bytes and len(raw) <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
    decode(raw, limits)
    text = raw.decode("ascii")
    namespace = name + "Syntax"
    lines = []
    definitions = {}
    source_size = 0
    offset = 0

    def emit(line):
        nonlocal source_size
        source_size += len(line) + 1  # Emitted declarations contain ASCII only.
        require(source_size <= source_limit, "KERNEL_SOURCE_BYTE_LIMIT")
        lines.append(line)

    def define(expression):
        if expression not in definitions:
            ref = f"p{len(definitions)}"
            emit(f"def {ref} := {expression}")
            definitions[expression] = ref
        return definitions[expression]

    def join(operation, parts):
        while len(parts) > 1:
            paired = [define(f"{operation} {parts[i]} {parts[i + 1]}")
                      for i in range(0, len(parts) - 1, 2)]
            if len(parts) % 2:
                paired.append(parts[-1])
            parts = paired
        return parts[0]

    def whitespace():
        nonlocal offset
        match = _SPACE.match(text, offset)
        offset = match.end()
        spelling = match.group()
        parts = [spelling[i:i + piece_length] for i in range(0, len(spelling), piece_length)]
        return join("joinSpaces", [define(f"space {json.dumps(p)} (by rfl)") for p in parts or [""]])

    def token():
        nonlocal offset
        match = _STRING.match(text, offset)
        require(match is not None, "WIRE_GRAMMAR_TOKEN")
        offset = match.end()
        spelling = match.group()
        body = spelling[1:-1]
        if len(body) <= piece_length:
            return define(f"token {json.dumps(body)} {json.dumps(json.loads(spelling))} (by rfl)")
        pieces = []
        start = 0
        for atom in _ATOM.finditer(body):
            if atom.end() - start >= piece_length or atom.end() == len(body):
                chunk = body[start:atom.end()]
                decoded = json.loads('"' + chunk + '"')
                pieces.append(define(f"piece {json.dumps(chunk)} {json.dumps(decoded)} (by rfl)"))
                start = atom.end()
        return define("finishToken " + join("joinPieces", pieces))

    def consume(spelling):
        nonlocal offset
        require(text.startswith(spelling, offset), "WIRE_GRAMMAR_TOKEN")
        offset += len(spelling)

    def container(opening):
        is_object = opening == "{"
        closing = "}" if is_object else "]"
        consume(opening)
        left = whitespace()
        if text[offset] == closing:
            consume(closing)
            return define(("emptyObject " if is_object else "emptyArray ") + left)
        entries = []
        while True:
            if is_object:
                key = token()
                middle = whitespace()
                consume(":")
                value = document()
                entries.append(define(f"member {left} {key} {middle} {value}"))
            else:
                entries.append(document(left))
            if text[offset] == closing:
                break
            consume(",")
            left = whitespace()
        consume(closing)
        tail = define(("lastEntry " if is_object else "one ") + entries[-1])
        for entry in reversed(entries[:-1]):
            if is_object:
                tail = define(f"prependEntry {entry} {tail} (by decide +kernel)")
            else:
                tail = define(f"prepend {entry} {tail}")
        return define(("object " if is_object else "array ") + tail)

    def document(left=None):
        left = whitespace() if left is None else left
        first = text[offset]
        if first in "{[":
            node = container(first)
        elif first == '"':
            node = define("quoted " + token())
        elif first in _LITERALS:
            spelling = _LITERALS[first]
            consume(spelling)
            node = spelling + "Node"
        else:
            match = _INTEGER.match(text, offset)
            require(match is not None, "WIRE_GRAMMAR_TOKEN")
            spelling = match.group()
            consume(spelling)
            node = define(f"intNode {json.dumps(spelling)} ({spelling}) (by rfl)")
        return define(f"framed {left} {node} {whitespace()}")

    for line in ("noncomputable section" if noncomputable else "section",
                 "set_option maxRecDepth 40000", "set_option maxHeartbeats 6000000",
                 f"namespace {namespace}", f"open {MODULE}"):
        emit(line)
    root = f"{namespace}.{document()}"
    require(offset == len(text), "WIRE_GRAMMAR_TRAILING")
    emit(f"end {namespace}")
    emit(f"def {name}Bytes : List UInt8 := {root}.bytes")
    emit(f"def {name}Value : GeoLean.Wire.Value := {root}.value")
    emit(f"theorem {name}Valid : GeoLean.Wire.Grammar.ByteDocument {name}Bytes {name}Value :=")
    emit(f"  {root}.bytes_sound")
    emit("end")
    return "\n".join(lines) + "\n"
