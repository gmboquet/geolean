import GeoLean.Geochemistry.StableIsotopeFractionation

/-! Thiagarajan et al. (2020), Materials and Methods, p. 3994, and methane Dataset S1.
A rounding comparison of the table's paired central estimates. The SE columns
describe measurement uncertainty and do not enter this arithmetic check. -/
namespace GeoLean.Geochemistry.MethaneCalibrationTable
open GeoLean.Geochemistry.StableIsotopeFractionation

def curve {K : Type*} [Field K] (quadratic : Bool) (kelvin : K) : K :=
  let x := 10^6 / kelvin^2
  if quadratic then 708/1000*x - 117/10000*x^2 - 337/1000
  else 708/1000*x - 117/10000*x - 337/1000

theorem published_forms (T : ℝ) : curve false T = printedDelta18 T ∧
    curve true T = calibratedDelta18 T := by
  constructor <;> norm_num [curve, printedDelta18, calibratedDelta18, reciprocalKelvinSquared]

theorem decreasing_on_table_domain (q : Bool) {a b : ℝ} (lower : 250 ≤ a) (order : a ≤ b) :
    curve q b ≤ curve q a := by
  have pos : 0 < a := by linarith
  have posB : 0 < b := pos.trans_le order
  let x := (10^6 : ℝ) / a^2
  let y := (10^6 : ℝ) / b^2
  have hxy : y ≤ x := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos pos)
    (by nlinarith [mul_nonneg (sub_nonneg.mpr order) (add_pos pos posB).le])
  have hx : x ≤ 16 := by
    apply (div_le_iff₀ (sq_pos_of_pos pos)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr lower) (show 0 ≤ a + 250 by linarith)]
  cases q with
  | false =>
    change 708/1000*y - 117/10000*y - 337/1000 ≤ 708/1000*x - 117/10000*x - 337/1000
    linarith
  | true =>
    change 708/1000*y - 117/10000*y^2 - 337/1000 ≤ 708/1000*x - 117/10000*x^2 - 337/1000
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy)
      (show 0 ≤ 708/1000 - 117/10000*(x+y) by linarith)]

/-- Central temperature in Celsius, Δ18 in per mille, Δ18 half rounding unit. -/
abbrev Sample := ℚ × ℚ × ℚ

def overlaps (q : Bool) (row : Sample) : Bool :=
  let kelvin := row.1 + 273.15
  decide (curve q (kelvin + 0.5) ≤ row.2.1 + row.2.2 ∧
    row.2.1 - row.2.2 ≤ curve q (kelvin - 0.5))

/-- Any unrounded value that gives both printed central estimates must pass
the endpoint comparison. This does not assume a known historic calibration. -/
theorem rounding_requires_overlap (q : Bool) (row : Sample) (temp : ℝ)
    (domain : 250 ≤ (row.1 : ℝ) + 273.15 - 0.5)
    (tLo : (row.1 : ℝ) + 273.15 - 0.5 ≤ temp) (tHi : temp ≤ (row.1 : ℝ) + 273.15 + 0.5)
    (dLo : (row.2.1 : ℝ) - row.2.2 ≤ curve q temp)
    (dHi : curve q temp ≤ (row.2.1 : ℝ) + row.2.2) : overlaps q row = true := by
  have a := (decreasing_on_table_domain q (domain.trans tLo) tHi).trans dHi
  have b := dLo.trans (decreasing_on_table_domain q domain tLo)
  unfold overlaps
  apply decide_eq_true
  constructor
  · apply (Rat.cast_le (K := ℝ)).mp
    cases q <;> norm_num [curve] at a ⊢ <;> exact a
  · apply (Rat.cast_le (K := ℝ)).mp
    cases q <;> norm_num [curve] at b ⊢ <;> exact b

def samples : List Sample := [
  -- Dataset S1, page 1
  (198, 2.7, 0.05), (185, 2.9, 0.05), (169, 3.1, 0.05), (189, 2.8, 0.05),
  (207, 2.6, 0.05), (179, 3.0, 0.05), (207, 2.6, 0.05), (195, 2.8, 0.05),
  (245, 2.3, 0.05), (191, 2.8, 0.05), (155, 3.3, 0.05), (101, 4.1, 0.05),
  (34, 6.0, 0.05), (48, 5.6, 0.05), (118, 3.8, 0.05), (88, 4.4, 0.05),
  (52, 5.3, 0.05), (70, 4.9, 0.05), (63, 5.0, 0.05), (86, 4.5, 0.05),
  (85, 4.5, 0.05), (180, 2.9, 0.05), (123, 3.7, 0.05), (162, 3.1, 0.05),
  (128, 3.6, 0.05), (106, 4.0, 0.05), (91, 4.4, 0.05), (57, 5.2, 0.05),
  (73, 4.8, 0.05), (109, 4.0, 0.05), (97, 4.1, 0.05), (36, 5.8, 0.05),
  (39, 5.7, 0.05), (35, 5.8, 0.05), (200, 2.6, 0.05), (187, 2.8, 0.05),
  -- Dataset S1, page 2
  (152, 3.2, 0.05), (130, 3.6, 0.05), (69, 4.9, 0.05), (74, 4.8, 0.05),
  (194, 2.7, 0.05), (122, 3.7, 0.05), (239, 2.2, 0.05), (206, 2.6, 0.05),
  (206, 2.5, 0.05), (267, 2.0, 0.05), (193, 2.7, 0.05), (242, 2.2, 0.05),
  (244, 2.2, 0.05), (225, 2.3, 0.05), (154, 3.2, 0.05), (258, 2.0, 0.05),
  (240, 2.2, 0.05), (216, 2.4, 0.05), (194, 2.7, 0.05), (198, 2.6, 0.05),
  (219, 2.4, 0.05), (248, 2.1, 0.05), (224, 2.4, 0.05), (160, 3.1, 0.05),
  (223, 2.4, 0.05), (329, 1.6, 0.05), (208, 2.5, 0.05), (278, 1.9, 0.05),
  (248, 2.1, 0.05), (189, 2.8, 0.05), (193, 2.7, 0.05), (213, 2.5, 0.05),
  (232, 2.3, 0.05), (184, 2.8, 0.05), (149, 3.3, 0.05), (128, 3.6, 0.05),
  (187, 2.8, 0.05), (151, 3.3, 0.05), (141, 3.4, 0.05),
  -- Dataset S1, page 3
  (87, 4.4, 0.05), (127, 3.7, 0.05), (123, 3.7, 0.05), (163, 3.1, 0.05),
  (270, 1.9, 0.05), (158, 3.2, 0.05), (209, 2.5, 0.05), (170, 3.0, 0.05),
  (275, 1.9, 0.05), (153, 2.7, 0.05), (190, 2.7, 0.05), (183, 2.8, 0.05),
  (183, 2.8, 0.05), (245, 2.2, 0.05), (177, 2.9, 0.05), (231, 2.3, 0.05),
  (198, 2.6, 0.05), (224, 2.4, 0.05), (194, 2.7, 0.05), (207, 2.5, 0.05),
  (75, 4.7, 0.05), (88, 4.4, 0.05), (36, 5.8, 0.05), (52, 5.3, 0.05),
  (37, 5.8, 0.05), (48, 5.4, 0.05), (78, 4.7, 0.05), (55, 5.3, 0.05),
  (18, 6.4, 0.05), (57, 5.2, 0.05), (94, 4.3, 0.05), (31, 6.0, 0.05),
  (52, 5.3, 0.05), (96, 4.3, 0.05), (71, 4.8, 0.05), (124, 3.7, 0.05),
  (106, 4.0, 0.05), (179, 2.9, 0.05), (221, 2.38, 0.005),
  -- Dataset S1, page 4
  (167, 3.03, 0.005), (182, 2.83, 0.005), (169, 3, 0.5), (214, 2.46, 0.005),
  (200, 2.62, 0.005)]

def classifications : List (Bool × Bool) :=
  samples.map (fun row => (overlaps false row, overlaps true row))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem dataset_s1_rounding_counts :
    samples.length = 119 ∧ (samples.all (fun row => decide (250 ≤ row.1 + 273.15 - 0.5))) = true ∧
    classifications.count (true, true) = 2 ∧ classifications.count (true, false) = 3 ∧
    classifications.count (false, true) = 81 ∧ classifications.count (false, false) = 33 := by
  decide +kernel

#print axioms published_forms
#print axioms decreasing_on_table_domain
#print axioms rounding_requires_overlap
#print axioms dataset_s1_rounding_counts

end GeoLean.Geochemistry.MethaneCalibrationTable
