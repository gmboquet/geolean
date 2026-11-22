import GeoLean.General.SolverSource

namespace GeoLean.ExactCSRSourceFixture

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.General.LinearSystem GeoLean.General.SolverSource

set_option maxRecDepth 8192

private def ascii (text : String) : List UInt8 :=
  text.toList.map (fun c => UInt8.ofNat c.toNat)

private def originalOperator :=
  r#"{"kind":"csr/v1","n":2,"rows":[0,2,4],"columns":[0,1,0,1],"values":["4/1","1/1","1/1","3/1"]}"#

private def alternateOperator :=
  r#"{"kind":"csr/v1","n":2,"rows":[0,1,2],"columns":[0,1],"values":["5/1","4/1"]}"#

private def packetBytes (operator : String) :=
  ascii (r#"{"format":"scicert-solver-certificate/0.1","operator":"# ++ operator ++
    r#","rhs":["5/1","4/1"],"candidate":["1/1","1/1"],
    "stability":{"model":"symmetric-diagonal-dominance/v1","operator":"original","lower":"2/1"},
    "residual":{"norm":"euclidean/v1","upper":"0/1"},
    "arithmetic":{"model":"exact-rational/v1","outward_rounding":"not-required"},
    "preconditioner":null,"qoi":{"offset":"0/1","weights":["1/1","-1/1"]},
    "error_channels":{
      "algebraic":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "boundary":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "data":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "geometry":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "quadrature":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "reconstruction":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"},
      "roundoff":{"status":"bound","bound":"0/1","basis":"exact original algebraic problem"}
    },"resource_bounds":{"max_dimension":2,"max_nonzeros":4,"max_arithmetic_bits":32}}"#)

private def requestBytes (operator : String) :=
  ascii (r#"{"format":"scicert-linear-solve-claim/0.1","operator":"# ++ operator ++
    r#","rhs":["5/1","4/1"],"candidate":["1/1","1/1"],
    "qoi":{"offset":"0/1","weights":["1/1","-1/1"]},"coordinate_radius":"0/1"}"#)

private def originalCSR : CSR := ⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩
private def alternateCSR : CSR := ⟨2, [0, 1, 2], [0, 1], [5, 4]⟩
private def approximation (csr : CSR) : Approximation := ⟨csr, [5, 4], [1, 1], some ⟨0, [1, -1]⟩⟩
private def packet (csr : CSR) : Packet := ⟨approximation csr, .dominance 2, 0⟩
private def request : Claim := ⟨approximation originalCSR, 0⟩
private def limits : Limits := {bytes := 65536, depth := 24, nodes := 8192}

private def soundFixture :
    OriginalCertificate (packetBytes originalOperator) (requestBytes originalOperator) limits 32 request where
  data := packet originalCSR
  eta := 0
  packet_decoded := by decide +kernel
  request_decoded := by decide +kernel
  exact_problem := rfl
  numeric_valid := by decide +kernel

theorem original_request_denotation : request.denotation := soundFixture.sound.2

theorem original_request_operator_exact :
    (decodeBytes (decodeClaim 32) (requestBytes originalOperator) limits).map
      (fun claim => claim.approximation.operator) = some originalCSR :=
  congrArg (Option.map (fun claim : Claim => claim.approximation.operator)) soundFixture.request_decoded

private def duplicateColumn :=
  r#"{"kind":"csr/v1","n":2,"rows":[0,2,2],"columns":[0,0],"values":["1/1","2/1"]}"#

private def incompleteOperator :=
  r#"{"kind":"csr/v1","n":2,"rows":[0,2,4],"values":["4/1","1/1","1/1","3/1"]}"#

private def outOfRangeColumn :=
  r#"{"kind":"csr/v1","n":2,"rows":[0,1,2],"columns":[0,2],"values":["1/1","2/1"]}"#

theorem duplicate_column_refused : (decodeBytes (decodeCSR 32) (ascii duplicateColumn) limits).isNone = true := by
  decide +kernel

theorem column_outside_dimension_refused :
    (decodeBytes (decodeCSR 32) (ascii outOfRangeColumn) limits).isNone = true := by
  decide +kernel

theorem incomplete_operator_refused :
    (decodeBytes (decodeClaim 32) (requestBytes incompleteOperator) limits).isNone = true := by
  decide +kernel

/-- The alternative matrix satisfies the same residual and radius bound.
Only exact request binding rejects it for the original solve. -/
example : Valid (packet alternateCSR) 0 0 := by decide +kernel

theorem foreign_operator_refused :
    ¬ Nonempty (OriginalCertificate (packetBytes alternateOperator) (requestBytes originalOperator) limits 32 request) := by
  rintro ⟨certificate⟩
  have decoded : decodeBytes (decodePacket 32) (packetBytes alternateOperator) limits =
      some (packet alternateCSR) := by decide +kernel
  have equal := congrArg Packet.approximation (Option.some.inj (decoded.symm.trans certificate.packet_decoded))
  have foreign : (packet alternateCSR).approximation ≠ request.approximation := by decide +kernel
  exact foreign (equal.trans certificate.exact_problem)

#print axioms original_request_denotation
#print axioms original_request_operator_exact
#print axioms duplicate_column_refused
#print axioms column_outside_dimension_refused
#print axioms incomplete_operator_refused
#print axioms foreign_operator_refused

end GeoLean.ExactCSRSourceFixture
