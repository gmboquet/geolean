import GeoLean.Wire.Scientific.Roots.RootObjects
import Mathlib.Data.List.Dedup

namespace GeoLean.Scientific.Roots
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims

def canonicalRefs {kind} (refs : List (TypedRef kind)) : List (TypedRef kind) :=
  refs.dedup.mergeSort (fun a b => decide (a.raw.digest ≤ b.raw.digest))

def witnessPremises (entries : List Graph.Entry) : RuleWitness → Option (List (TypedRef "certificate"))
  | .assume _ | .stability _ _ | .exponential _ _ _ | .nonempty _ _ => some []
  | .cut _ replacement source => some (canonicalRefs [source,replacement])
  | .residual _ _ _ _ stability => some [stability]
  | .coordinate _ _ _ _ bound | .enclosure _ _ _ bound => some [bound]
  | .mean _ enclosure _ tail => some (canonicalRefs [enclosure,tail])
  | .coverageEvent coverage _ | .physical coverage _ _ _ | .falseAcceptance coverage _ => some [coverage]
  | .eventUnion atoms => do
    let bounds ← atoms.mapM (fun r => do
      let atom ← resolveObject entries "risk-atom" riskAtomCodec r
      some atom.payload.value.bound)
    some (canonicalRefs bounds)
  | .eventImplication _ implication source => do
    let atom ← resolveObject entries "risk-atom" riskAtomCodec source
    some (canonicalRefs [atom.payload.value.bound,implication])

def witnessAssumptions : RuleWitness → List (TypedRef "assumption")
  | .assume a => [a]
  | .physical _ a _ _ => [a]
  | _ => []
def isCut : RuleWitness → Bool | .cut .. => true | _ => false

def preferredRisk (first second : RiskAtomData) : Bool := decide
  (first.failure.value < second.failure.value ∨
    (first.failure.value = second.failure.value ∧ first.bound.raw.digest ≤ second.bound.raw.digest))
def insertRisk (chosen : List RiskAtomData) (candidate : RiskAtomData) : List RiskAtomData :=
  match chosen.find? (fun a => a.event == candidate.event) with
  | none => candidate::chosen
  | some previous => if preferredRisk previous candidate then chosen
      else candidate::chosen.filter (fun a => a.event != candidate.event)

theorem insertRisk_mem {chosen : List RiskAtomData} {candidate atom : RiskAtomData}
    (member : atom ∈ insertRisk chosen candidate) : atom = candidate ∨ atom ∈ chosen := by
  cases prior : chosen.find? (fun a => a.event == candidate.event) with
  | none => simpa [insertRisk, prior] using member
  | some previous =>
    by_cases keep : preferredRisk previous candidate = true
    · exact Or.inr (by simpa [insertRisk, prior, keep] using member)
    · have inserted : atom ∈ candidate :: chosen.filter (fun a => a.event != candidate.event) := by
        simpa [insertRisk, prior, keep] using member
      rcases List.mem_cons.mp inserted with same | filtered
      · exact Or.inl same
      · exact Or.inr (List.mem_filter.mp filtered).1

theorem insertRisk_unique {chosen : List RiskAtomData} (candidate : RiskAtomData)
    (unique : (chosen.map RiskAtomData.event).Nodup) :
    ((insertRisk chosen candidate).map RiskAtomData.event).Nodup := by
  cases prior : chosen.find? (fun a => a.event == candidate.event) with
  | none =>
    have fresh : candidate.event ∉ chosen.map RiskAtomData.event := by
      intro member
      obtain ⟨old, located, same⟩ := List.mem_map.mp member
      exact List.find?_eq_none.mp prior old located (by simp [same])
    simp [insertRisk, prior, fresh, unique]
  | some previous =>
    by_cases keep : preferredRisk previous candidate = true
    · simpa [insertRisk, prior, keep] using unique
    · let filtered := chosen.filter (fun a => a.event != candidate.event)
      have fresh : candidate.event ∉ filtered.map RiskAtomData.event := by
        intro member
        obtain ⟨old, located, same⟩ := List.mem_map.mp member
        have different := (List.mem_filter.mp located).2
        simp [same] at different
      have retained : (filtered.map RiskAtomData.event).Nodup :=
        unique.sublist (List.filter_sublist.map RiskAtomData.event)
      simpa only [insertRisk, prior, if_neg keep, List.map_cons, List.nodup_cons] using And.intro fresh retained

def chooseRiskAtoms (atoms : List RiskAtomData) : List RiskAtomData :=
  atoms.foldl insertRisk []

private theorem foldedRisk_mem {chosen atoms : List RiskAtomData} {atom : RiskAtomData}
    (member : atom ∈ atoms.foldl insertRisk chosen) : atom ∈ chosen ∨ atom ∈ atoms := by
  induction atoms generalizing chosen with
  | nil => exact Or.inl member
  | cons first rest induction =>
    rcases induction (chosen := insertRisk chosen first) member with inserted | remaining
    · rcases insertRisk_mem inserted with same | prior
      · exact Or.inr (List.mem_cons.mpr (Or.inl same))
      · exact Or.inl prior
    · exact Or.inr (List.mem_cons_of_mem first remaining)

theorem chooseRiskAtoms_mem {atoms : List RiskAtomData} {atom : RiskAtomData}
    (member : atom ∈ chooseRiskAtoms atoms) : atom ∈ atoms := by
  simpa using (foldedRisk_mem (chosen := []) member)

private theorem foldedRisk_unique (atoms chosen : List RiskAtomData)
    (unique : (chosen.map RiskAtomData.event).Nodup) :
    ((atoms.foldl insertRisk chosen).map RiskAtomData.event).Nodup := by
  induction atoms generalizing chosen with
  | nil => exact unique
  | cons first rest induction =>
    exact induction (insertRisk chosen first) (insertRisk_unique first unique)

theorem chooseRiskAtoms_unique (atoms : List RiskAtomData) :
    ((chooseRiskAtoms atoms).map RiskAtomData.event).Nodup :=
  foldedRisk_unique atoms [] (by simp)

private theorem insertRisk_event_mem (chosen : List RiskAtomData) (candidate : RiskAtomData)
    (event : TypedRef "event") :
    event ∈ (insertRisk chosen candidate).map RiskAtomData.event ↔
      event = candidate.event ∨ event ∈ chosen.map RiskAtomData.event := by
  cases found : chosen.find? (fun atom => atom.event == candidate.event) with
  | none => simp [insertRisk, found]
  | some previous =>
    by_cases keep : preferredRisk previous candidate = true
    · have same : previous.event = candidate.event :=
        beq_iff_eq.mp (List.find?_some (p := fun atom : RiskAtomData => atom.event == candidate.event) found)
      have present : candidate.event ∈ chosen.map RiskAtomData.event :=
        List.mem_map.mpr ⟨previous, List.mem_of_find?_eq_some found, same⟩
      simp only [insertRisk, found, if_pos keep]
      exact ⟨Or.inr, fun h => h.elim (fun eq => by simpa only [eq] using present) id⟩
    · simp only [insertRisk, found, if_neg keep, List.map_cons, List.mem_cons]
      constructor
      · rintro (same | retained)
        · exact Or.inl same
        · obtain ⟨atom, member, exactEvent⟩ := List.mem_map.mp retained
          exact Or.inr (List.mem_map.mpr ⟨atom, (List.mem_filter.mp member).1, exactEvent⟩)
      · rintro (same | present)
        · exact Or.inl same
        · by_cases same : event = candidate.event
          · exact Or.inl same
          · obtain ⟨atom, member, exactEvent⟩ := List.mem_map.mp present
            exact Or.inr (List.mem_map.mpr ⟨atom,
              List.mem_filter.mpr ⟨member, by simpa [exactEvent] using same⟩, exactEvent⟩)

private theorem foldedRisk_event_mem (atoms chosen : List RiskAtomData) (event : TypedRef "event") :
    event ∈ (atoms.foldl insertRisk chosen).map RiskAtomData.event ↔
      event ∈ chosen.map RiskAtomData.event ∨ event ∈ atoms.map RiskAtomData.event := by
  induction atoms generalizing chosen with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons, ih, insertRisk_event_mem, List.map_cons, List.mem_cons]
    tauto

/-- Deduplication preserves exactly the event identities in the source roster. -/
theorem chooseRiskAtoms_events (atoms : List RiskAtomData) (event : TypedRef "event") :
    event ∈ (chooseRiskAtoms atoms).map RiskAtomData.event ↔ event ∈ atoms.map RiskAtomData.event := by
  simpa [chooseRiskAtoms] using foldedRisk_event_mem atoms [] event

private theorem preferredRisk_refl (atom : RiskAtomData) : preferredRisk atom atom = true := by
  simp [preferredRisk]

private theorem preferredRisk_trans {a b c : RiskAtomData}
    (ab : preferredRisk a b = true) (bc : preferredRisk b c = true) :
    preferredRisk a c = true := by
  simp only [preferredRisk, decide_eq_true_eq] at ab bc ⊢
  rcases ab with lt | ⟨eq, digests⟩
  · rcases bc with next | ⟨next, _⟩
    · exact Or.inl (lt.trans next)
    · exact Or.inl (lt.trans_le next.le)
  · rcases bc with next | ⟨next, order⟩
    · exact Or.inl (eq.le.trans_lt next)
    · exact Or.inr ⟨eq.trans next, String.le_trans digests order⟩

private theorem preferredRisk_reverse {a b : RiskAtomData}
    (reject : ¬ preferredRisk a b = true) : preferredRisk b a = true := by
  simp only [preferredRisk, decide_eq_true_eq] at reject ⊢
  rcases lt_trichotomy a.failure.value b.failure.value with lower | same | greater
  · exact (reject (Or.inl lower)).elim
  · refine Or.inr ⟨same.symm, ?_⟩
    rcases String.le_total a.bound.raw.digest b.bound.raw.digest with earlier | later
    · exact (reject (Or.inr ⟨same, earlier⟩)).elim
    · exact later
  · exact Or.inl greater

private theorem sameRiskEvent {atoms : List RiskAtomData}
    (unique : (atoms.map RiskAtomData.event).Nodup) {a b : RiskAtomData}
    (aMem : a ∈ atoms) (bMem : b ∈ atoms) (same : a.event = b.event) : a = b := by
  induction atoms with
  | nil => simp at aMem
  | cons first rest ih =>
    have parts : first.event ∉ rest.map RiskAtomData.event ∧ (rest.map RiskAtomData.event).Nodup := by
      simpa only [List.map_cons, List.nodup_cons] using unique
    obtain ⟨fresh, restUnique⟩ := parts
    rcases List.mem_cons.mp aMem with eqA | inA
    · subst a
      rcases List.mem_cons.mp bMem with eqB | inB
      · exact eqB.symm
      · exact (fresh (List.mem_map.mpr ⟨b, inB, same.symm⟩)).elim
    · rcases List.mem_cons.mp bMem with eqB | inB
      · subst b
        exact (fresh (List.mem_map.mpr ⟨a, inA, same⟩)).elim
      · exact ih restUnique inA inB

private theorem insertRisk_preferred {chosen : List RiskAtomData}
    (unique : (chosen.map RiskAtomData.event).Nodup) (candidate : RiskAtomData)
    {source : RiskAtomData} (member : source ∈ candidate :: chosen) :
    ∃ selected ∈ insertRisk chosen candidate,
      selected.event = source.event ∧ preferredRisk selected source = true := by
  cases prior : chosen.find? (fun atom => atom.event == candidate.event) with
  | none =>
    exact ⟨source, by simpa only [insertRisk, prior] using member, rfl, preferredRisk_refl source⟩
  | some previous =>
    have previousMem := List.mem_of_find?_eq_some prior
    have sameEvent : previous.event = candidate.event :=
      beq_iff_eq.mp (List.find?_some (p := fun atom : RiskAtomData => atom.event == candidate.event) prior)
    by_cases keep : preferredRisk previous candidate = true
    · simp only [insertRisk, prior, if_pos keep]
      rcases List.mem_cons.mp member with eq | inChosen
      · subst source
        exact ⟨previous, previousMem, sameEvent, keep⟩
      · exact ⟨source, inChosen, rfl, preferredRisk_refl source⟩
    · simp only [insertRisk, prior, if_neg keep]
      rcases List.mem_cons.mp member with eq | inChosen
      · subst source
        exact ⟨candidate, List.mem_cons_self, rfl, preferredRisk_refl candidate⟩
      · by_cases sourceEvent : source.event = candidate.event
        · have eq := sameRiskEvent unique previousMem inChosen (sameEvent.trans sourceEvent.symm)
          subst source
          exact ⟨candidate, List.mem_cons_self, sameEvent.symm, preferredRisk_reverse keep⟩
        · refine ⟨source, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨inChosen, ?_⟩),
            rfl, preferredRisk_refl source⟩
          simpa using sourceEvent

private theorem foldedRisk_preferred (atoms chosen : List RiskAtomData)
    (unique : (chosen.map RiskAtomData.event).Nodup) (source : RiskAtomData)
    (member : source ∈ chosen ∨ source ∈ atoms) :
    ∃ selected ∈ atoms.foldl insertRisk chosen,
      selected.event = source.event ∧ preferredRisk selected source = true := by
  induction atoms generalizing chosen source with
  | nil =>
    exact ⟨source, member.resolve_right (by simp), rfl, preferredRisk_refl source⟩
  | cons first rest ih =>
    rw [List.foldl_cons]
    have nextUnique := insertRisk_unique first unique
    by_cases later : source ∈ rest
    · exact ih (insertRisk chosen first) nextUnique source (Or.inr later)
    · have available : source ∈ first :: chosen := by
        rcases member with old | incoming
        · exact List.mem_cons_of_mem _ old
        · exact List.mem_cons.mpr (Or.inl ((List.mem_cons.mp incoming).resolve_right later))
      obtain ⟨next, nextMem, nextEvent, notWorse⟩ := insertRisk_preferred unique first available
      obtain ⟨best, bestMem, bestEvent, bestOrder⟩ :=
        ih (insertRisk chosen first) nextUnique next (Or.inl nextMem)
      exact ⟨best, bestMem, bestEvent.trans nextEvent, preferredRisk_trans bestOrder notWorse⟩

/-- The selected atom uses the least declared budget for its exact event.
At equal risk, it uses the least bound-certificate digest. -/
theorem chooseRiskAtoms_preferred {atoms : List RiskAtomData} {selected source : RiskAtomData}
    (chosen : selected ∈ chooseRiskAtoms atoms) (original : source ∈ atoms)
    (sameEvent : selected.event = source.event) :
    selected.failure.value < source.failure.value ∨
      (selected.failure.value = source.failure.value ∧ selected.bound.raw.digest ≤ source.bound.raw.digest) := by
  obtain ⟨best, located, event, preferred⟩ :=
    foldedRisk_preferred atoms [] (by simp) source (Or.inr original)
  have same := sameRiskEvent (chooseRiskAtoms_unique atoms) chosen located (sameEvent.trans event.symm)
  subst best
  simpa only [preferredRisk, decide_eq_true_eq] using preferred

/- Every declared bound is validated. Only the deterministic minimum bound for
   each event is needed by the union proof and therefore contributes hypotheses. -/
def witnessActivePremises (entries : List Graph.Entry) (witness : RuleWitness) : Option (List (TypedRef "certificate")) :=
  match witness with
  | .eventUnion atoms => do
    let values ← atoms.mapM (fun r => do
      let atom ← resolveObject entries "risk-atom" riskAtomCodec r
      some atom.payload.value)
    some (canonicalRefs ((chooseRiskAtoms values).map (fun a => a.bound)))
  | _ => witnessPremises entries witness

/- Approval is supplied by the verifier host, never extracted from a bundle.
   The matching theorem binds bytes to this approval; it does not establish that
   the host actually ran that environment or replace its installation receipt. -/
def SupportedEnvironment (e : EnvironmentData) : Prop :=
  e.leanCommit = "797c613eb9b6d4ec95db23e3e00af9ac6657f24b" ∧
  e.mathlibCommit = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7" ∧
  e.profile = "spd-bernoulli-mean/v1" ∧
  e.dependencyLock.digest = "sha256:d1208145605d20579ecc91977126e7647e0216a3f7b7d2b9a55d33d040bcd0b8" ∧
  e.dependencyLock.bytes = 2786 ∧ e.axioms.length = 3 ∧ e.axioms.Nodup ∧
  ∀ name ∈ e.axioms,name ∈ ["propext","Classical.choice","Quot.sound"]
instance (e : EnvironmentData) : Decidable (SupportedEnvironment e) := by unfold SupportedEnvironment; infer_instance
structure EnvironmentApproval where
  approved : EnvironmentData
  valid : EnvironmentValid approved
  supported : SupportedEnvironment approved

def approvedEnvironment (approval : EnvironmentApproval) (e : EnvironmentData) : Prop :=
  environmentValue e = environmentValue approval.approved
instance (approval : EnvironmentApproval) (e : EnvironmentData) : Decidable (approvedEnvironment approval e) := by
  unfold approvedEnvironment; infer_instance

structure CertificateView (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") where
  header : BoundObject entries "certificate" certificateHeaderCodec reference
  witness : RuleWitness
  witnessSource : header.payload.value.witness = witnessValue witness
  witnessValid : WitnessValid witness
  rule : witnessRule witness = header.payload.value.rule
  environment : BoundObject entries "environment" environmentCodec header.payload.value.environment
  approved : approvedEnvironment approval environment.payload.value
  premises : witnessPremises entries witness = some header.payload.value.premises
  active : List (TypedRef "certificate")
  activeSource : witnessActivePremises entries witness = some active
  activeDeclared : ∀ r ∈ active,r ∈ header.payload.value.premises
  conclusion : TypedStatement entries header.payload.value.conclusion

def readCertificate (fuel : Nat) (entries : List Graph.Entry) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") : Option (CertificateView entries approval reference) := do
  let header ← resolveObject entries "certificate" certificateHeaderCodec reference
  match decoded : decodeWitness header.payload.value.rule header.payload.value.witness with
  | none => none
  | some witness => do
    let environment ← resolveObject entries "environment" environmentCodec header.payload.value.environment
    if approved : approvedEnvironment approval environment.payload.value then
      match used : witnessPremises entries witness with
      | none => none
      | some premises =>
        if same : premises = header.payload.value.premises then
          match activeSource : witnessActivePremises entries witness with
          | none => none
          | some active =>
            if activeDeclared : ∀ r ∈ active,r ∈ header.payload.value.premises then
              let conclusion ← elaborateStatement fuel entries header.payload.value.conclusion
              let facts := decodeWitness_source decoded
              some ⟨header,witness,facts.1,facts.2.1,facts.2.2,environment,approved,used.trans (congrArg some same),
                active,activeSource,activeDeclared,conclusion⟩
            else none
        else none
    else none

noncomputable def certificateClaim {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") (world : World) : Prop :=
  ∃ view : CertificateView entries approval reference,statementMeaning unique view.conclusion world

theorem certificateMeaning_coherent {entries approval reference} (unique : Graph.UniqueEntries entries)
    (world : World) (first second : CertificateView entries approval reference) :
    statementMeaning unique first.conclusion world ↔ statementMeaning unique second.conclusion world := by
  rcases first with ⟨fh,fw,fs,fv,fr,fe,fa,fp,fd,fx,fy,fc⟩
  rcases second with ⟨sh,sw,ss,sv,sr,se,sa,sp,sd,sx,sy,sc⟩
  have headers := boundObject_unique unique fh sh
  subst sh
  exact statementMeaning_coherent unique world fc sc

theorem certificateClaim_view {entries approval reference} (unique : Graph.UniqueEntries entries)
    (world : World) (view : CertificateView entries approval reference) :
    certificateClaim unique approval reference world ↔ statementMeaning unique view.conclusion world := by
  constructor
  · rintro ⟨other,proof⟩
    exact (certificateMeaning_coherent unique world other view).mp proof
  · intro proof; exact ⟨view,proof⟩

theorem statementMeaning_refs_equal {entries firstRef secondRef} (unique : Graph.UniqueEntries entries)
    (world : World) (first : TypedStatement entries firstRef) (second : TypedStatement entries secondRef)
    (same : firstRef = secondRef) : statementMeaning unique first world ↔ statementMeaning unique second world := by
  subst secondRef
  exact statementMeaning_coherent unique world first second

#print axioms certificateMeaning_coherent
#print axioms certificateClaim_view
#print axioms statementMeaning_refs_equal
#print axioms chooseRiskAtoms_preferred
end GeoLean.Scientific.Roots
