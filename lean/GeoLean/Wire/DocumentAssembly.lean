import GeoLean.Wire.ParserSoundness
import GeoLean.Wire.GrammarAscii

/-! Compositional witnesses of exact JSON syntax. Each token and each container
has a derivation before its parent is assembled. -/
namespace GeoLean.Wire.DocumentAssembly
open Grammar

structure Token where
  chars : List Char
  value : String
  sound : StringToken chars value

def token (body value : String)
    (h : stringLoop value.length (body.length+2) (body.toList ++ ['"']) [] 0 = .ok (value,[])) : Token := by
  refine ⟨'"' :: (body.toList ++ ['"']),value,?_⟩
  obtain ⟨t, e, ht, _⟩ := string_token_sound h
  have same : body.toList = t := List.append_cancel_right e
  exact same.symm ▸ ht

/-- Independently checked string pieces can be joined without rescanning the prefix. -/
structure Piece where
  body : List Char
  decoded : List Char
  sound : Characters body decoded

def piece (body value : String)
    (h : stringLoop value.length (body.length+2) (body.toList ++ ['"']) [] 0 = .ok (value,[])) : Piece := by
  refine ⟨body.toList, value.toList, ?_⟩
  obtain ⟨t,cs,original,ok,e,_⟩ := stringLoop_sound (Nat.zero_le _) h
  have he : body.toList = t := List.append_cancel_right original
  have ev : value = String.mk cs := by simpa using e
  rw [he,ev]
  exact ok

private theorem append_characters {a b c d : List Char} (left : Characters a b) (right : Characters c d) :
    Characters (a ++ c) (b ++ d) := by
  induction left with
  | nil => simpa using right
  | cons head tail ch chars h _ ih =>
    simpa [List.append_assoc] using Characters.cons head (tail ++ c) ch (chars ++ d) h ih

def joinPieces (p q : Piece) : Piece :=
  ⟨p.body ++ q.body, p.decoded ++ q.decoded, append_characters p.sound q.sound⟩

def finishToken (p : Piece) : Token :=
  ⟨'"' :: (p.body ++ ['"']), String.mk p.decoded, ⟨p.body,p.decoded,p.sound,rfl,rfl⟩⟩

structure Space where
  chars : List Char
  sound : White chars

def space (s : String) (ok : s.toList.takeWhile whitespace = s.toList) : Space :=
  ⟨s.toList, ok ▸ white_takeWhile s.toList⟩

def joinSpaces (left right : Space) : Space :=
  ⟨left.chars ++ right.chars, white_append left.sound right.sound⟩

structure Node where
  chars : List Char
  value : Value
  sound : Core chars value

structure Doc where
  chars : List Char
  value : Value
  sound : Document chars value

/-- Encode the exact lexical spelling from the assembled syntax, including
whitespace and escape sequences. ASCII follows from the grammar derivation. -/
def Doc.bytes (d : Doc) : List UInt8 := Canonical.toBytes d.chars

theorem Doc.bytes_sound (d : Doc) : ByteDocument d.bytes d.value :=
  Canonical.document_toBytes d.sound

def quoted (t : Token) : Node := ⟨t.chars, .string t.value, .string _ _ t.sound⟩

def intNode (s : String) (v : Int) (h : integer s.toList = .ok (v,[])) : Node := by
  refine ⟨s.toList,.integer v,.integer _ _ ?_⟩
  obtain ⟨t,e,ht⟩ := integer_sound h
  simp only [List.append_nil] at e
  exact e.symm ▸ ht

def framed (l : Space) (n : Node) (r : Space) : Doc :=
  ⟨l.chars ++ n.chars ++ r.chars, n.value, .framed _ _ _ _ l.sound n.sound r.sound⟩

structure Items where
  chars : List Char
  head : Value
  tail : List Value
  sound : Elements chars (head::tail)

def one (d : Doc) : Items := ⟨d.chars,d.value,[],.one _ _ d.sound⟩
def prepend (d : Doc) (t : Items) : Items :=
  ⟨d.chars ++ [','] ++ t.chars, d.value, t.head :: t.tail, .more _ _ _ _ _ d.sound t.sound⟩
def array (xs : Items) : Node :=
  ⟨'[' :: (xs.chars ++ [']']), .array (xs.head::xs.tail), .array _ _ xs.sound⟩
def emptyArray (s : Space) : Node :=
  ⟨'[' :: (s.chars ++ [']']), .array [], .array _ _ (.empty _ s.sound)⟩

structure Member where
  chars : List Char
  field : String × Value
  sound : Field chars field

def member (l : Space) (k : Token) (m : Space) (d : Doc) : Member :=
  ⟨l.chars ++ k.chars ++ m.chars ++ [':'] ++ d.chars, (k.value,d.value), .entry _ _ _ _ _ _ l.sound k.sound m.sound d.sound⟩

structure Entries where
  chars : List Char
  head : String × Value
  tail : List (String × Value)
  sound : Members chars (head::tail)

def lastEntry (e : Member) : Entries := ⟨e.chars,e.field,[],.one _ _ e.sound⟩
def prependEntry (e : Member) (t : Entries) (fresh : e.field.1 ∉ (t.head::t.tail).map Prod.fst) : Entries :=
  ⟨e.chars ++ [','] ++ t.chars, e.field, t.head::t.tail,
   .more _ _ _ _ _ e.sound t.sound (fun _ mem eq => fresh (eq ▸ List.mem_map_of_mem mem))⟩
def object (xs : Entries) : Node :=
  ⟨'{' :: (xs.chars ++ ['}']), .object (xs.head::xs.tail), .object _ _ xs.sound⟩
def emptyObject (s : Space) : Node :=
  ⟨'{' :: (s.chars ++ ['}']), .object [], .object _ _ (.empty _ s.sound)⟩

def nullNode : Node := ⟨['n','u','l','l'], .null, .null⟩
def trueNode : Node := ⟨['t','r','u','e'], .bool true, .true⟩
def falseNode : Node := ⟨['f','a','l','s','e'], .bool false, .false⟩

theorem byte_document (d : Doc) (bs : List UInt8)
    (ascii : bs.all (fun b => b.toNat ≤ 127) = true)
    (same : bs.map (fun b => Char.ofNat b.toNat) = d.chars) : ByteDocument bs d.value := by
  refine ⟨?_,same ▸ d.sound⟩
  simpa using ascii

#print axioms byte_document
#print axioms Doc.bytes_sound
end GeoLean.Wire.DocumentAssembly
