import GeoLean.Language.V1.CompilerRecords
namespace RecordOriginalProgram
open GeoLean.Language.V1
open CompilerNative
open CompilerRecords

def integer : CompilerRecords.Ty := .base (.atom (.scalar .integer))
def readingName := ascii "Reading"
def schema : Schema := ⟨readingName,[⟨ascii "value",.base (.atom (.scalar .integer))⟩]⟩
def construct : CompilerRecords.Expr := .construct readingName [none] [.base (.base (.base (.number (ascii "7"))))]
def decls : List CompilerRecords.Decl := [⟨ascii "reading",construct,none⟩,⟨ascii "result",.field (.name (ascii "reading")) (ascii "value"),none⟩]
def schemaIR : IRSchema := ⟨readingName,⟨51,85⟩,[⟨ascii "value",⟨68,82⟩,⟨75,82⟩,.base (.atom (.scalar .integer)),integer⟩],.record readingName,[ascii "pure"]⟩
def sevenIR : CompilerRecords.IR := .node ⟨108,109⟩ integer (.base (.base (.base (.number ⟨108,109⟩ (some .integer) (ascii "7"))))) []
def constructorIR : CompilerRecords.IR := .node ⟨100,110⟩ (.record readingName) (.construct readingName ⟨100,107⟩ [none] [⟨108,109⟩] [0] [(ascii "value",integer)] (.record readingName) [ascii "pure"]) [sevenIR]
def fieldIR : CompilerRecords.IR := .node ⟨125,138⟩ integer (.field (ascii "value") 0) [.node ⟨125,132⟩ (.record readingName) (.name (ascii "reading")) []]
def instructions : List CompilerRecords.IRDecl := [⟨ascii "reading",⟨86,111⟩,.record readingName,none,constructorIR⟩,⟨ascii "result",⟨112,139⟩,integer,none,fieldIR⟩]
def limits : Limits := ⟨1000,128,256,1000,1000,1000⟩
def expected : CompilerRecords.Outcome := ⟨.success,none,some (pack ⟨.atom (.scalar .integer),.atom (.scalar (.number 7))⟩),5,[.binding ⟨86,111⟩,.binding ⟨112,139⟩],none⟩
def originalBytes : List UInt8 := [108, 97, 110, 103, 117, 97, 103, 101, 32, 34, 49, 46, 48, 34, 59, 32, 109, 111, 100, 117, 108, 101, 32, 110, 97, 116, 105, 118, 101, 46, 114, 101, 97, 100, 105, 110, 103, 32, 118, 101, 114, 115, 105, 111, 110, 32, 34, 49, 34, 59, 10, 114, 101, 99, 111, 114, 100, 32, 82, 101, 97, 100, 105, 110, 103, 32, 123, 32, 118, 97, 108, 117, 101, 58, 32, 73, 110, 116, 101, 103, 101, 114, 59, 32, 125, 10, 108, 101, 116, 32, 114, 101, 97, 100, 105, 110, 103, 32, 61, 32, 82, 101, 97, 100, 105, 110, 103, 40, 55, 41, 59, 10, 108, 101, 116, 32, 114, 101, 115, 117, 108, 116, 32, 61, 32, 114, 101, 97, 100, 105, 110, 103, 46, 118, 97, 108, 117, 101, 59]

theorem original_program :
    sourceHeader (ascii "native.reading") (ascii "1") = true ∧
    namedModulePrefix (ascii "native.reading") (ascii "1") ++ schema.bytes ++ [10] ++
      List.flatten ((decls.map CompilerRecords.Decl.bytes).intersperse [10]) = originalBytes ∧
    lowerProgram 51 [schema] decls = some ([schemaIR],instructions) ∧
    CompilerRecords.outcome (CompilerRecords.sourceDecls [schema] [] limits 86 decls) = expected ∧
    CompilerRecords.outcome (CompilerRecords.irDecls [schema] [] limits instructions) = expected ∧
    serialized [schema] expected.value = some (.base (.scalar (.number 7))) := by decide +kernel

def resourceCases : List (Limits × CompilerRecords.Outcome) := [(⟨100000, 64, 16384, 100000, 0, 65536⟩,⟨.resource,some .resourceLimit,none,3,[],some ⟨100, 110⟩⟩),(⟨100000, 64, 16384, 100000, 10000, 0⟩,⟨.resource,some .resourceLimit,none,3,[],some ⟨100, 110⟩⟩),(⟨100000, 0, 16384, 100000, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,1,[],some ⟨100, 110⟩⟩),(⟨100000, 1, 16384, 100000, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,2,[],some ⟨100, 107⟩⟩),(⟨2, 64, 16384, 100000, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,3,[],some ⟨108, 109⟩⟩),(⟨4, 64, 16384, 100000, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,5,[.binding ⟨86, 111⟩],some ⟨125, 132⟩⟩),(⟨100000, 64, 16384, 0, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,3,[],some ⟨86, 111⟩⟩),(⟨100000, 64, 2, 100000, 10000, 65536⟩,⟨.resource,some .resourceLimit,none,3,[],some ⟨108, 109⟩⟩)]
theorem resource_controls : resourceCases.all (fun (lim,expected) =>
    decide (CompilerRecords.outcome (CompilerRecords.sourceDecls [schema] [] lim 86 decls) = expected) &&
    decide (CompilerRecords.outcome (CompilerRecords.irDecls [schema] [] lim instructions) = expected)) = true := by decide +kernel

def cycle : Schema := ⟨ascii "Cycle",[⟨ascii "next",.record (ascii "Cycle")⟩]⟩
theorem type_controls : schemasValid [cycle] = false ∧
    schemasValid [⟨ascii "R",[⟨ascii "abs",.base (.atom (.scalar .integer))⟩,⟨ascii "Integer",.base (.atom (.scalar .integer))⟩]⟩] = true ∧
    schemasValid [⟨ascii "R",[⟨ascii "if",.base (.atom (.scalar .integer))⟩]⟩] = false ∧
    arrayTypeValid (.array (.scalar .integer) (some (List.replicate 9 1))) = false ∧
    arrayTypeValid (.array (.scalar .integer) (some [65537])) = false ∧
    arrayTypeValid (.array (.scalar .integer) (some [256,257])) = false ∧
    compatible (.record readingName) (.record (ascii "Other")) = false ∧
    (lower 1024 [schema] [] none 10 (.field construct (ascii "missing"))).isNone = true ∧
    (lower 1024 [schema] [] none 10 (.construct readingName [some (ascii "missing")] [.base (.base (.base (.number (ascii "7"))))])).isNone = true := by decide +kernel

#print axioms RecordOriginalProgram.resource_controls
#print axioms RecordOriginalProgram.type_controls

#print axioms RecordOriginalProgram.original_program
end RecordOriginalProgram
