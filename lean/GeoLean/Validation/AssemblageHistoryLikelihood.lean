import GeoLean.Validation.AssemblageObservationMass

/-! Exact decoded histories put normalized weight on the truth states of
one admitted assay. A common observed event and shared response fraction
determine their likelihoods and normalized posterior masses. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General.AssemblageLikelihoodSource

structure AdmittedAtom (assay : Assay) (atom : Atom) : Prop where
  weight : 0 ≤ atom.probability ∧ atom.probability ≤ 1
  response : ∃ row ∈ assay.assemblages, row.truth = atom.truth

theorem decodeAtom_admitted {assay value atom} (accepted : decodeAtom assay value = some atom) :
    AdmittedAtom assay atom := by
  simp only [decodeAtom, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, decoded⟩ := accepted
  split at decoded
  · rename_i covered
    simp only [Option.bind_eq_some_iff] at decoded
    obtain ⟨_, _, _, weight, exact⟩ := decoded
    cases exact
    refine ⟨probability_bounds weight, ?_⟩
    obtain ⟨row, present, sameTruth⟩ := List.any_eq_true.mp covered
    exact ⟨row, present, of_decide_eq_true sameTruth⟩
  · contradiction

structure AdmittedHistory (assay : Assay) (history : History) : Prop where
  prior : 0 ≤ history.prior ∧ history.prior ≤ 1
  atoms : ∀ atom ∈ history.distribution, AdmittedAtom assay atom
  weight_total : history.distribution.foldl (fun total atom => total + atom.probability) 0 = 1

theorem decodeHistory_admitted {assay value history} (accepted : decodeHistory assay value = some history) :
    AdmittedHistory assay history := by
  simp only [decodeHistory, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, priorRead, _, _, _, distributionRead, decoded⟩ := accepted
  split at decoded
  · rename_i valid
    cases decoded
    refine ⟨probability_bounds priorRead, fun atom present => ?_, valid.2.2.2⟩
    obtain ⟨_, read⟩ := array_decoded_member distributionRead present
    exact decodeAtom_admitted read
  · contradiction

structure AdmittedPacket (packet : Packet) : Prop where
  valid : packet.Valid
  response : ∀ row ∈ packet.assay.assemblages, AdmittedAssemblage row
  target : AdmittedHistory packet.assay packet.target
  alternative : AdmittedHistory packet.assay packet.alternative
  fraction : 0 ≤ packet.sharedFraction ∧ packet.sharedFraction ≤ 1

private theorem decodePacket_admitted {value packet} (accepted : decodePacket value = some packet)
    (valid : packet.Valid) : AdmittedPacket packet := by
  simp only [decodePacket, Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_, _, _, _, _, _, _, _, _, assayRead, _, _, _, _, _, _, presented⟩ := accepted
  split at presented
  · simp only [Option.bind_eq_some_iff] at presented
    obtain ⟨_, _, _, _, _, targetRead, _, alternativeRead, _, _, _, fractionRead, _, _, _, _, decoded⟩ := presented
    cases decoded
    exact ⟨valid, decodeAssay_admitted assayRead, decodeHistory_admitted targetRead,
      decodeHistory_admitted alternativeRead, probability_bounds fractionRead⟩
  · contradiction

theorem decodeValidPacket_admitted {value packet} (accepted : decodeValidPacket value = some packet) :
    AdmittedPacket packet := by
  have valid := decodeValidPacket_identity accepted
  unfold decodeValidPacket at accepted
  split at accepted
  · contradiction
  · rename_i read
    split at accepted
    · cases accepted
      exact decodePacket_admitted read valid
    · contradiction

private def atomMass (assay : Assay) (observed : List Call) (fraction : ℚ) (atom : Atom) : ℚ :=
  match assay.assemblages.find? (fun row => row.truth == atom.truth) with
  | none => 0
  | some row => atom.probability * assemblageLikelihood row observed fraction

theorem AdmittedAtom.exact_response {assay atom} (admitted : AdmittedAtom assay atom) :
    ∃ row ∈ assay.assemblages,
      assay.assemblages.find? (fun row => row.truth == atom.truth) = some row ∧ row.truth = atom.truth := by
  cases found : assay.assemblages.find? (fun row => row.truth == atom.truth) with
  | none =>
    obtain ⟨row, present, same⟩ := admitted.response
    exact False.elim ((List.find?_eq_none.mp found row present) (by simp [same]))
  | some row =>
    exact ⟨row, List.mem_of_find?_eq_some found, rfl, by
      simpa only [beq_iff_eq] using List.find?_some found⟩

private theorem foldl_sum {α : Type} (term : α → ℚ) (rows : List α) (initial : ℚ) :
    rows.foldl (fun running row => running + term row) initial = initial + (rows.map term).sum := by
  induction rows generalizing initial with
  | nil => simp
  | cons first rest ih => simp [ih, add_assoc]

private theorem historyLikelihood_sum (assay : Assay) (observed : List Call) (fraction : ℚ) (history : History) :
    historyLikelihood assay observed fraction history =
      (history.distribution.map (atomMass assay observed fraction)).sum := by
  let step (running : ℚ) (atom : Atom) :=
    match assay.assemblages.find? (fun row => row.truth == atom.truth) with
    | none => running
    | some row => running + atom.probability * assemblageLikelihood row observed fraction
  have same : step = fun running atom => running + atomMass assay observed fraction atom := by
    funext running atom
    cases found : assay.assemblages.find? (fun row => row.truth == atom.truth) <;> simp [step, atomMass, found]
  change history.distribution.foldl step 0 = _
  rw [same, foldl_sum, zero_add]

private theorem sum_bounds {α : Type} (mass weight : α → ℚ) (rows : List α)
    (bounded : ∀ row ∈ rows, 0 ≤ mass row ∧ mass row ≤ weight row) :
    0 ≤ (rows.map mass).sum ∧ (rows.map mass).sum ≤ (rows.map weight).sum := by
  induction rows with
  | nil => simp
  | cons first rest ih =>
    have head := bounded first List.mem_cons_self
    have tail := ih fun row enrolled => bounded row (List.mem_cons_of_mem _ enrolled)
    simp only [List.map_cons, List.sum_cons]
    exact ⟨add_nonneg head.1 tail.1, add_le_add head.2 tail.2⟩

theorem AdmittedHistory.likelihood_bounds {assay history} (admitted : AdmittedHistory assay history)
    (response : ∀ row ∈ assay.assemblages, AdmittedAssemblage row) (observed : List Call)
    {fraction : ℚ} (selected : 0 ≤ fraction ∧ fraction ≤ 1) :
    0 ≤ historyLikelihood assay observed fraction history ∧ historyLikelihood assay observed fraction history ≤ 1 := by
  have weightTotal := admitted.weight_total
  rw [foldl_sum, zero_add] at weightTotal
  have bounded := sum_bounds (atomMass assay observed fraction) Atom.probability history.distribution (by
    intro atom present
    have valid := admitted.atoms atom present
    obtain ⟨row, enrolled, found, _⟩ := valid.exact_response
    rw [atomMass, found]
    have likelihood := (response row enrolled).likelihood_bounds observed selected
    exact ⟨mul_nonneg valid.weight.1 likelihood.1, by
      simpa using mul_le_mul_of_nonneg_left likelihood.2 valid.weight.1⟩)
  rw [historyLikelihood_sum, ← weightTotal]
  exact bounded

def NormalizedReplay (result : ReplayResult) : Prop :=
  0 < result.conditioningMass ∧
    (∀ history ∈ result.histories, (0 ≤ history.likelihood ∧ history.likelihood ≤ 1) ∧
      0 ≤ history.posterior ∧ history.posterior ≤ 1) ∧
    (result.histories.map HistoryResult.posterior).sum = 1

theorem AdmittedPacket.normalized_replay {packet} (admitted : AdmittedPacket packet) :
    NormalizedReplay (replayResult packet) := by
  have positive : 0 < conditioningMass packet := admitted.valid.2.2.2.2.2.2
  have lower := admitted.target.likelihood_bounds admitted.response packet.observation.calls admitted.fraction
  have upper := admitted.alternative.likelihood_bounds admitted.response packet.observation.calls admitted.fraction
  have first : 0 ≤ historyMass packet.assay packet.observation.calls packet.sharedFraction packet.target :=
    mul_nonneg admitted.target.prior.1 lower.1
  have second : 0 ≤ historyMass packet.assay packet.observation.calls packet.sharedFraction packet.alternative :=
    mul_nonneg admitted.alternative.prior.1 upper.1
  refine ⟨positive, ?_, ?_⟩
  · intro history present
    simp only [replayResult, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · refine ⟨lower, div_nonneg first positive.le, (div_le_iff₀ positive).mpr ?_⟩
      simpa only [one_mul] using le_add_of_nonneg_right second
    · refine ⟨upper, div_nonneg second positive.le, (div_le_iff₀ positive).mpr ?_⟩
      simpa only [one_mul] using le_add_of_nonneg_left first
  · simp only [replayResult, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, historyResult]
    rw [← add_div]
    exact div_self (ne_of_gt positive)

theorem decodeReplay_normalized {bytes limits result}
    (accepted : decodeBytes decodeReplay bytes limits = some result) : NormalizedReplay result := by
  obtain ⟨_, _, _, decoded⟩ := decodeBytes_sound accepted
  simp only [decodeReplay, Option.bind_eq_bind, Option.bind_eq_some_iff] at decoded
  obtain ⟨packet, original, exact⟩ := decoded
  cases exact
  exact (decodeValidPacket_admitted original).normalized_replay

#print axioms decodeAtom_admitted
#print axioms decodeHistory_admitted
#print axioms decodeValidPacket_admitted
#print axioms AdmittedAtom.exact_response
#print axioms AdmittedHistory.likelihood_bounds
#print axioms AdmittedPacket.normalized_replay
#print axioms decodeReplay_normalized

end GeoLean.Validation.AssemblageObservation
