import GeoLean.Wire.Scientific.Requests

set_option maxRecDepth 10000
namespace GeoLean.Scientific

def emptyEnv (K : ScalarModel) : Env K [] := fun v => nomatch v
def one : Term [] (.quantity dimensionless) := .literal 1 dimensionless
def zero : Term [] (.quantity dimensionless) := .literal 0 dimensionless
def badDivision : Term [] (.quantity dimensionless) := .div one zero dimensionless rfl
def deadDivision : Term [] (.quantity dimensionless) := .ite (.boolean false) badDivision one

theorem dead_branch_has_undefined_guard : ¬ Safe (emptyEnv rationalModel) deadDivision := by
  simp [deadDivision,badDivision,Safe,denote,rationalModel,zero]

theorem dead_branch_selected_value_is_one : denote (emptyEnv rationalModel) deadDivision = (1 : Rat) := rfl

theorem unsafe_expression_not_evaluated : evaluate (emptyEnv rationalModel) deadDivision = none := by
  simp [evaluate,dead_branch_has_undefined_guard]

def hiddenGuard : Formula [] := .implies .falsity (.eq badDivision zero)

theorem false_antecedent_does_not_hide_guard :
    truth (emptyEnv rationalModel) hiddenGuard ∧ ¬ Meaning (emptyEnv rationalModel) hiddenGuard := by
  simp [hiddenGuard,truth,Meaning,WellDefined,badDivision,Safe,denote,rationalModel,zero]

def observed : Binder := ⟨.quantity dimensionless,[.publicData,.observed "study-a"]⟩
def latent : Binder := ⟨.quantity dimensionless,[.latent "theta"]⟩
def hiddenLatent : Term [observed,latent] (.quantity dimensionless) :=
  .ite (.boolean true) (.var (.zero observed [latent])) (.var (.succ observed (.zero latent [])))

theorem dead_branch_retains_latent_information : .latent "theta" ∈ hiddenLatent.effects := by decide
theorem public_is_not_a_dependency : .publicData ∉ hiddenLatent.effects := by decide
theorem latent_policy_rejected : ¬ EffectBound hiddenLatent (fun s => s = .observed "study-a") := by
  intro h
  have bad := h (.latent "theta") dead_branch_retains_latent_information
  cases bad

def sourceVariable : Term [observed] (.quantity dimensionless) := .var (.zero observed [])
def unsafeSubstitution : Substitution [observed] []
  | _, .zero _ _ => badDivision

theorem substitution_cannot_drop_its_safety_premise :
    Safe (pullEnv unsafeSubstitution (emptyEnv rationalModel)) sourceVariable ∧
      ¬ Safe (emptyEnv rationalModel) (substitute unsafeSubstitution sourceVariable) := by
  simp [sourceVariable,substitute,unsafeSubstitution,badDivision,Safe,denote,rationalModel,zero]

def publicQuantity : Binder := ⟨.quantity dimensionless,[]⟩
def sevenSubstitution : Substitution [publicQuantity] []
  | _, .zero _ _ => .literal 7 dimensionless
def quantified : Formula [publicQuantity] := .all publicQuantity
  (.eq (.var (.zero publicQuantity [publicQuantity])) (.var (.succ publicQuantity (.zero publicQuantity []))))

theorem substitution_avoids_binder_capture : substituteFormula sevenSubstitution quantified =
    .all publicQuantity (.eq (.var (.zero publicQuantity [])) (.literal 7 dimensionless)) := rfl

theorem rational_nonreduced_rejected : rational? "2/4" = none := by decide
theorem rational_negative_zero_rejected : rational? "-0/1" = none := by decide
theorem rational_zero_denominator_rejected : rational? "1/0" = none := by decide
theorem rational_reduced_zero_accepted : rational? "0/1" = some 0 := by decide
theorem rational_negative_accepted : rational? "-3/7" = some (mkRat (-3) 7) := by decide

def largeUnit : Dimension := ⟨[127,0,0,0,0,0,0],by decide⟩
def lengthUnit : Dimension := ⟨[1,0,0,0,0,0,0],by decide⟩

theorem unit_overflow_rejected : infer [] (.mul (.literal 1 largeUnit) (.literal 1 lengthUnit)) = none := by rfl
theorem unit_mismatch_rejected : infer [] (.add (.literal 1 dimensionless) (.literal 1 lengthUnit)) = none := by rfl
theorem boolean_is_not_quantity : infer [] (.add (.boolean true) (.natural 1)) = none := by rfl
theorem variable_out_of_scope_rejected : infer [] (.var 0) = none := by rfl

def nominalA : Ty := .vector ⟨2,by decide⟩ dimensionless "frame" "domain-a"
def nominalB : Ty := .vector ⟨2,by decide⟩ dimensionless "frame" "domain-b"
def nominalContext : Context := [⟨nominalA,[]⟩,⟨nominalB,[]⟩]

theorem nominal_conversion_rejected : infer nominalContext (.ite (.boolean true) (.var 0) (.var 1)) = none := by rfl
theorem same_nominal_branch_accepted : (infer nominalContext (.ite (.boolean true) (.var 0) (.var 0))).isSome = true := by decide
theorem boolean_wire_is_not_index : decodeRaw 4 (.object [("index",.bool false),("tag",.string "var")]) = none := by decide
theorem extra_type_field_rejected : decodeType (.object [("extra",.null),("tag",.string "nat")]) = none := by decide
theorem unknown_symbol_rejected : decodeRaw 4 (callValue "producer.solver/v1" []) = none := by decide
theorem duplicate_public_rejected : decodeBinder (binderValue ⟨.nat,[.publicData,.publicData]⟩) = none := by decide

#print axioms dead_branch_has_undefined_guard
#print axioms dead_branch_selected_value_is_one
#print axioms unsafe_expression_not_evaluated
#print axioms false_antecedent_does_not_hide_guard
#print axioms dead_branch_retains_latent_information
#print axioms public_is_not_a_dependency
#print axioms latent_policy_rejected
#print axioms substitution_cannot_drop_its_safety_premise
#print axioms substitution_avoids_binder_capture
#print axioms rational_nonreduced_rejected
#print axioms rational_negative_zero_rejected
#print axioms rational_zero_denominator_rejected
#print axioms rational_reduced_zero_accepted
#print axioms rational_negative_accepted
#print axioms unit_overflow_rejected
#print axioms unit_mismatch_rejected
#print axioms boolean_is_not_quantity
#print axioms variable_out_of_scope_rejected
#print axioms nominal_conversion_rejected
#print axioms same_nominal_branch_accepted
#print axioms boolean_wire_is_not_index
#print axioms extra_type_field_rejected
#print axioms unknown_symbol_rejected
#print axioms duplicate_public_rejected
end GeoLean.Scientific
