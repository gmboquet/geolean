import GeoLean.Language.V1.RuntimeSemantics

namespace GeoLean.RuntimeInitializerFailureFixture

open GeoLean.Language.V1.RuntimeSemantics

private def original : String :=
  include_str "../../fixtures/language_v1_runtime/initializer-failure.sci"

private def digest : String :=
  "sha256:91f6f5d6c0382b8544d56412a15b262d96eff3c89cb18b0fd24f71ba71496e78"

private def atByte (start finish line column : Nat) : SourceSpan :=
  ⟨digest, original.utf8ByteSize, start, finish, line, column⟩

private def readyBinding := atByte 67 81 4 1
private def readyValue := atByte 79 80 4 13
private def functionDeclaration := atByte 82 143 5 1
private def returnStatement := atByte 124 141 6 3
private def division := atByte 131 140 6 10
private def numerator := atByte 131 136 6 10
private def denominator := atByte 139 140 6 18
private def requestedBinding := atByte 144 170 8 1
private def call := atByte 160 169 8 17
private def callee := atByte 160 166 8 17
private def argument := atByte 167 168 8 24
private def laterBinding := atByte 171 185 9 1
private def laterValue := atByte 183 184 9 13

private def sourceMatches (location : SourceSpan) (text : String) : Bool :=
  let bytes := original.toUTF8.data.toList
  let before := bytes.take location.start
  let spelling := (bytes.drop location.start).take (location.finish - location.start)
  spelling == text.toUTF8.data.toList &&
    location.line == before.count 10 + 1 &&
    location.column == (before.reverse.takeWhile (· != 10)).length + 1

theorem projected_spans_match_original :
    original.utf8ByteSize = 186 ∧
      [(readyBinding, "let ready = 5;"), (readyValue, "5"),
        (functionDeclaration, "fn divide(value: Integer) -> Rational {\n  return value / 0;\n}"),
        (returnStatement, "return value / 0;"), (division, "value / 0"), (numerator, "value"),
        (denominator, "0"), (requestedBinding, "let requested = divide(1);"), (call, "divide(1)"),
        (callee, "divide"), (argument, "1"), (laterBinding, "let later = 9;"), (laterValue, "9")].all
          (fun (location, text) => sourceMatches location text) = true := by
  decide +kernel

private def number (location : SourceSpan) (text : String) (value : ℚ) : Expr :=
  .number location text 0 1 value

private def admittedModule : GeoLean.Language.V1.RuntimeSemantics.Module :=
  ⟨digest, original.utf8ByteSize, [
    .letBinding readyBinding "ready" (number readyValue "5" 5),
    .function functionDeclaration "divide" ["value"] [
      .returnValue returnStatement
        (.binary division .div (.name numerator "value") (number denominator "0" 0))
    ],
    .letBinding requestedBinding "requested"
      (.call call (.name callee "divide") [(argument, none, number argument "1" 1)]),
    .letBinding laterBinding "later" (number laterValue "9" 9)
  ]⟩

private def expected : ExecutionResult :=
  ⟨.failure ⟨"DIVISION_BY_ZERO", "division denominator is zero", division⟩, 8,
    [.binding 67 "ready", .call 160 "divide", .callFailed 160 "divide" "DIVISION_BY_ZERO"]⟩

/-- One earlier literal followed by the call, callee, argument, return,
division and its two operands accounts for all eight steps. -/
theorem exact_failed_initializer_trace : execute admittedModule "requested" defaultLimits = expected := by
  decide +kernel

#print axioms projected_spans_match_original
#print axioms exact_failed_initializer_trace

private def missingFailedCall : ExecutionResult :=
  { expected with trace := expected.trace.dropLast }

/-- Keeping the original failure and step count does not admit an incomplete trace. -/
theorem missing_failed_call_trace_refused :
    execute admittedModule "requested" defaultLimits ≠ missingFailedCall := by
  rw [exact_failed_initializer_trace]
  decide +kernel

#print axioms missing_failed_call_trace_refused

end GeoLean.RuntimeInitializerFailureFixture
