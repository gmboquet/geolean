import GeoLean.Proof.Source

namespace GeoLean.ProofEffectTests
open GeoLean.Proof.Program GeoLean.Scientific.Shared

def declarations : List Declaration := [⟨"false",.falsity⟩,⟨"true",.truth⟩]
def truth : Node := ⟨"t",.truth,.truth⟩
def assumedFalse : Node := ⟨"f",.falsity,.assume "false"⟩
def assumedTrue : Node := ⟨"a",.truth,.assume "true"⟩
def select (nodes : List Node) : Selected := ⟨declarations,nodes,"r"⟩
def request (claim : Formula) (ids : List String) : Request := ⟨"",0,"r",claim,ids⟩
def accepted (nodes : List Node) (claim : Formula) (ids : List String) :=
  (certify (select nodes) (request claim ids) [] []).isSome

theorem self_cut_retains : accepted [assumedFalse,⟨"r",.falsity,.cut "false" "f" "f"⟩] .falsity ["false"] = true := by decide +kernel
theorem self_cut_not_closed : accepted [assumedFalse,⟨"r",.falsity,.cut "false" "f" "f"⟩] .falsity [] = false := by decide +kernel
theorem independent_cut : accepted [assumedTrue,truth,⟨"r",.truth,.cut "true" "a" "t"⟩] .truth [] = true := by decide +kernel
theorem mismatched_replacement : accepted [assumedFalse,truth,⟨"r",.falsity,.cut "false" "f" "t"⟩] .falsity [] = false := by decide +kernel
theorem unused_false_not_dropped : accepted [truth,assumedFalse,
  ⟨"pair",.conjunction .truth .falsity,.conjunction "t" "f"⟩,
  ⟨"r",.truth,.left "pair"⟩] .truth [] = false := by decide +kernel
theorem validation_not_active : accepted [truth,assumedFalse,⟨"r",.truth,.validate "t" "f"⟩] .truth [] = true := by decide +kernel
theorem invalid_validation_rejected : accepted [truth,⟨"wrong",.falsity,.truth⟩,
  ⟨"r",.truth,.validate "t" "wrong"⟩] .truth [] = false := by decide +kernel
theorem implication_discharges : accepted [assumedFalse,
  ⟨"r",.implication .falsity .falsity,.introduce "false" "f"⟩] (.implication .falsity .falsity) [] = true := by decide +kernel
theorem application_restores_effect : accepted [assumedFalse,
  ⟨"i",.implication .falsity .falsity,.introduce "false" "f"⟩,
  ⟨"r",.falsity,.apply "i" "f"⟩] .falsity ["false"] = true := by decide +kernel
theorem application_not_closed : accepted [assumedFalse,
  ⟨"i",.implication .falsity .falsity,.introduce "false" "f"⟩,
  ⟨"r",.falsity,.apply "i" "f"⟩] .falsity [] = false := by decide +kernel
theorem false_elimination_not_closed : accepted [assumedFalse,
  ⟨"r",.truth,.falseElim "f"⟩] .truth [] = false := by decide +kernel
theorem foreign_goal_rejected : accepted [⟨"r",.truth,.truth⟩] .falsity [] = false := by decide +kernel

#print axioms self_cut_retains
#print axioms self_cut_not_closed
#print axioms independent_cut
#print axioms mismatched_replacement
#print axioms unused_false_not_dropped
#print axioms validation_not_active
#print axioms invalid_validation_rejected
#print axioms implication_discharges
#print axioms application_restores_effect
#print axioms application_not_closed
#print axioms false_elimination_not_closed
#print axioms foreign_goal_rejected
end GeoLean.ProofEffectTests
