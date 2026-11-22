import GeoLean.General.TemporalTargetSource
import Mathlib.MeasureTheory.Measure.Dirac

namespace GeoLean.TemporalTargetSourceFixture
open GeoLean.General.TemporalTargetSource GeoLean.Wire MeasureTheory

private def pin := "sha256:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"

private def axisText (id direction epoch : String) : String :=
  r#"{"canonical_meaning":"years-CE/v1","convention_id":""# ++ id ++
    r#"","direction":""# ++ direction ++ r#"","epoch_offset":""# ++ epoch ++
    r#"","source_digest":""# ++ pin ++ r#"","unit":"year"}"#

private def targetText (axis kind lower upper : String) : String :=
  r#"{"axis":"# ++ axis ++ r#","dimension":[0,0,1,0,0,0,0],"id":"event-age","kind":""# ++ kind ++
    r#"","operator":null,"scale":"1/1","support":{"lower":""# ++ lower ++ r#"","upper":""# ++ upper ++ r#""}}"#

private def valueText (epoch upper kind : String) : String :=
  let ce := axisText "ce" "forward" "0/1"
  r#"{"converted":"# ++ targetText ce kind "1850/1" upper ++ r#","destination":"# ++ ce ++
    r#","format":"scicert-temporal-target-conversion/0.1","target":"# ++
    targetText (axisText "bp-1950" "reverse" epoch) "nominal-age" "50/1" "100/1" ++ "}"

private def limits : Limits := {bytes := 2048, depth := 16, nodes := 128}

private def fromText (original : String) : Option Packet :=
  decodeBytes decodeValidPacket original.toUTF8.data.toList limits

private def bp : Axis := ⟨"bp-1950", .year, .reverse, 1950, pin⟩
private def ce : Axis := ⟨"ce", .year, .forward, 0, pin⟩
private def source : Target := ⟨"event-age", .nominalAge, timeDimension, 1, some bp, ⟨50, 100⟩, none⟩
private def destination : Target :=
  ⟨"event-age", .nominalAge, timeDimension, 1, some ce, ⟨1850, 1900⟩, none⟩

private def original := valueText "1950/1" "1900/1" "nominal-age"

theorem accepted_original_temporal_support :
    source.realSupport = destination.realSupport ∧ source.realSupport = Set.Icc 1850 1900 := by
  have accepted : fromText original = some ⟨source, ce, destination⟩ := by decide +kernel
  have same := (decodeBytes_realSupport_exact (bytes := original.toUTF8.data.toList)
    (limits := limits) (packet := ⟨source, ce, destination⟩) accepted).1
  change source.realSupport = destination.realSupport at same
  refine ⟨same, ?_⟩
  rw [same, Target.realSupport_canonical destination (by decide +kernel)]
  norm_num [destination, Target.canonicalSupport, Interval.realSupport, ordered,
    Axis.toCanonical, Axis.sign, Axis.scale, ce]

theorem changed_original_epoch_refused :
    (fromText (valueText "1951/1" "1900/1" "nominal-age")).isNone = true := by
  decide +kernel

theorem changed_converted_endpoint_refused :
    (fromText (valueText "1950/1" "1901/1" "nominal-age")).isNone = true := by
  decide +kernel

theorem changed_converted_kind_refused :
    (fromText (valueText "1950/1" "1900/1" "physical-time")).isNone = true := by
  decide +kernel

private noncomputable def ageLaw : Measure ℝ :=
  (1 / 2 : ENNReal) • (Measure.dirac 50 + Measure.dirac 100)

private noncomputable def canonicalLaw : Measure ℝ :=
  (1 / 2 : ENNReal) • (Measure.dirac 1850 + Measure.dirac 1900)

theorem original_uncertainty_atoms_are_exact :
    Measure.map bp.toCanonicalReal ageLaw = canonicalLaw := by
  have measurable := bp.continuous_toCanonicalReal.measurable
  have younger : bp.toCanonicalReal 50 = 1900 := by
    norm_num [bp, Axis.toCanonicalReal, Axis.sign, Axis.scale]
  have older : bp.toCanonicalReal 100 = 1850 := by
    norm_num [bp, Axis.toCanonicalReal, Axis.sign, Axis.scale]
  rw [ageLaw, canonicalLaw, Measure.map_smul, Measure.map_add _ _ measurable,
    Measure.map_dirac measurable, Measure.map_dirac measurable, younger, older, add_comm]

theorem original_packet_preserves_real_two_point_law :
    Measure.map ce.toCanonicalReal (Measure.map (bp.convertReal ce) ageLaw) = canonicalLaw := by
  have accepted : fromText original = some ⟨source, ce, destination⟩ := by decide +kernel
  obtain ⟨originalAxis, axisExact, _, _, sameLaw⟩ :=
    decodeBytes_temporal_law_exact (bytes := original.toUTF8.data.toList) (limits := limits)
      (packet := ⟨source, ce, destination⟩) accepted ageLaw
  change some bp = some originalAxis at axisExact
  cases Option.some.inj axisExact
  exact sameLaw.trans original_uncertainty_atoms_are_exact

private def averageTargetText (axis loss lower upper : String) : String :=
  r#"{"axis":"# ++ axis ++ r#","dimension":[0,0,1,0,0,0,0],"id":"window","kind":"averaged-state","operator":{"domain":""# ++
    pin ++ r#"","id":"uniform-time-mean","loss_contract":""# ++ loss ++
    r#""},"scale":"1/1","support":{"lower":""# ++ lower ++ r#"","upper":""# ++ upper ++ r#""}}"#

private def averageValueText (destinationLoss : String) (collapsed : Bool := false) : String :=
  let ce := axisText "ce" "forward" "0/1"
  let calendarLower := if collapsed then "1900/1" else "1850/1"
  let bpUpper := if collapsed then "50/1" else "100/1"
  r#"{"converted":"# ++ averageTargetText ce destinationLoss calendarLower "1900/1" ++
    r#","destination":"# ++ ce ++ r#","format":"scicert-temporal-target-conversion/0.1","target":"# ++
    averageTargetText (axisText "bp-1950" "reverse" "1950/1") "retained-loss" "50/1" bpUpper ++ "}"

private def averageOperator : AverageOperator := ⟨"uniform-time-mean", pin, "retained-loss"⟩
private def averagedSource : Target :=
  ⟨"window", .averagedState, timeDimension, 1, some bp, ⟨50, 100⟩, some averageOperator⟩
private def averagedDestination : Target :=
  ⟨"window", .averagedState, timeDimension, 1, some ce, ⟨1850, 1900⟩, some averageOperator⟩
private def averagedOriginal := averageValueText "retained-loss"

theorem actual_uniform_window_mean_preserved :
    averagedSource.uniformCanonicalMean (fun _ => 7) = 7 ∧
      averagedDestination.uniformCanonicalMean (fun _ => 7) = 7 := by
  have accepted : fromText averagedOriginal = some ⟨averagedSource, ce, averagedDestination⟩ := by
    decide +kernel
  have region : averagedSource.realSupport = Set.Icc (1850 : ℝ) 1900 := by
    rw [averagedSource.realSupport_canonical (by decide +kernel)]
    norm_num [averagedSource, Target.canonicalSupport, Interval.realSupport, ordered,
      Axis.toCanonical, Axis.sign, Axis.scale, bp]
  have mass : volume averagedSource.realSupport = ENNReal.ofReal 50 := by
    rw [region, Real.volume_Icc]
    norm_num
  have massReal : (volume averagedSource.realSupport).toReal = 50 := by
    rw [mass]
    norm_num
  letI : IsFiniteMeasure (volume.restrict averagedSource.realSupport) := ⟨by
    rw [Measure.restrict_apply_univ, mass]
    exact ENNReal.ofReal_lt_top⟩
  have integrable : IntegrableOn (fun _ : ℝ => (7 : ℝ)) averagedSource.realSupport :=
    integrable_const _
  have same := (decodeBytes_admittedUniformMean_exact
    (bytes := averagedOriginal.toUTF8.data.toList) (limits := limits)
    (packet := ⟨averagedSource, ce, averagedDestination⟩) accepted rfl
    averageOperator rfl (fun _ => 7) integrable).2.2.2.2
  have actual : averagedSource.uniformCanonicalMean (fun _ => 7) = 7 := by
    rw [Target.uniformCanonicalMean, massReal, integral_const, Measure.real,
      Measure.restrict_apply_univ, massReal, smul_eq_mul]
    norm_num
  exact ⟨actual, same.symm.trans actual⟩

theorem changed_averaging_loss_refused :
    (fromText (averageValueText "foreign-loss")).isNone = true := by
  decide +kernel

theorem collapsed_averaged_window_refused :
    (fromText (averageValueText "retained-loss" true)).isNone = true := by
  decide +kernel

#print axioms collapsed_averaged_window_refused
#print axioms actual_uniform_window_mean_preserved
#print axioms changed_averaging_loss_refused
#print axioms original_uncertainty_atoms_are_exact
#print axioms original_packet_preserves_real_two_point_law
#print axioms accepted_original_temporal_support
#print axioms changed_original_epoch_refused
#print axioms changed_converted_endpoint_refused
#print axioms changed_converted_kind_refused

end GeoLean.TemporalTargetSourceFixture
