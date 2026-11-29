import GeoLean.RiverFormation.R02.AxialRemap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Continuous receiver integrals for the finite piecewise-uniform original grain stock. -/

namespace GeoLean.RiverFormation.R02.AxialRemap

open MeasureTheory Set

noncomputable section

def Span.realSupport (span : Span) : Set ℝ := Ioc (span.lower : ℝ) (span.upper : ℝ)

variable {grains : ℕ}

def BedCell.densityAt (chart : Chart grains) (cell : BedCell grains) (grain : Fin grains) : ℝ → ℝ :=
  cell.span.realSupport.indicator (fun _ => (cell.linearDensity chart grain : ℝ))

private theorem BedCell.density_integrable (chart : Chart grains) (cell : BedCell grains) (grain : Fin grains) :
    Integrable (cell.densityAt chart grain) volume := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ioc
  exact integrableOn_const (by simp [Real.volume_Ioc])

/-- A donor contributes only the integral of its density on the intersection with the receiving cell. -/
theorem BedCell.transfer_integral (chart : Chart grains) (donor : BedCell grains) (receiver : Span)
    (grain : Fin grains) :
    (∫ position in receiver.realSupport, donor.densityAt chart grain position) = donor.transfer chart receiver grain := by
  have measurable : MeasurableSet donor.span.realSupport := measurableSet_Ioc
  rw [BedCell.densityAt, setIntegral_indicator measurable]
  simp only [Span.realSupport, Ioc_inter_Ioc, setIntegral_const,
    Real.volume_real_Ioc, smul_eq_mul, BedCell.transfer, Span.overlap,
    Rat.cast_mul, Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_zero]
  rw [min_comm (receiver.upper : ℝ), max_comm (receiver.lower : ℝ), max_comm _ (0 : ℝ), mul_comm]

private def densitySum (chart : Chart grains) (grain : Fin grains) (cells : List (BedCell grains)) (position : ℝ) : ℝ :=
  (cells.map fun cell => cell.densityAt chart grain position).sum

private theorem densitySum_integrable (chart : Chart grains) (grain : Fin grains) (cells : List (BedCell grains)) :
    Integrable (densitySum chart grain cells) volume := by
  induction cells with
  | nil => exact integrable_zero ℝ ℝ volume
  | cons cell _ tail => exact (cell.density_integrable chart grain).add tail

def Inventory.densityAt (chart : Chart grains) (opening : Inventory chart) (grain : Fin grains) : ℝ → ℝ :=
  densitySum chart grain opening.cells

private theorem densitySum_integral (chart : Chart grains) (grain : Fin grains) (cells : List (BedCell grains))
    (receiver : Span) :
    (∫ position in receiver.realSupport, densitySum chart grain cells position) =
      ((cells.map fun cell => cell.transfer chart receiver grain).sum : ℚ) := by
  induction cells with
  | nil => simp [densitySum]
  | cons cell rest tail =>
    change (∫ position in receiver.realSupport, cell.densityAt chart grain position + densitySum chart grain rest position) = _
    rw [integral_add (cell.density_integrable chart grain).integrableOn (densitySum_integrable chart grain rest).integrableOn,
      cell.transfer_integral chart receiver grain, tail]
    simp only [List.map_cons, List.sum_cons, Rat.cast_add]

/-- The exact remapped mass is the integral of the original donor field over the whole receiver. -/
theorem Inventory.remapped_integral (chart : Chart grains) (opening : Inventory chart) (receiver : Span)
    (grain : Fin grains) :
    (∫ position in receiver.realSupport, opening.densityAt chart grain position) = opening.remapped chart receiver grain :=
  densitySum_integral chart grain opening.cells receiver

end

end GeoLean.RiverFormation.R02.AxialRemap
