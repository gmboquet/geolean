import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith

/-! Original Lake Ohrid R01 chart and measurement supports.
The host authenticates public input bytes and extracts only role labels and depths.
Scientific datum correspondence is grounded in the selected DEEP publications. -/
-- source-selection.json: sha256:6aa040bdcce73eaf2374f5f64760ce81f945512a19dfa0304f44e76e3b7ee91e
-- fit-control-observations.json: sha256:e1e417493d66769c96653ee8fa0a0ed43c7e6a029e224e9b1e31f2cde91d1e40
-- tephra_overview: sha256:27463c8bd14cdfed3e50853a66e2030113915c60f2f11321db2c3cd7b94d3f45
-- v5_core_glass: sha256:412ee8b9775982bded1786384a2d89c123f0e6fc94659746e8cc1d3a77df0b66
-- v5_laboratory: sha256:bb27a7cc6b4d876a4ce983cf9a297838f70c0bd57cc5260d4a741f81634680f9
-- diatom_counts: sha256:05c714e75f8cfa9c3c75cd6e820f912dfef73aa1c40c3c140352c23900c1b794
-- checkpoint_vocabulary: sha256:7d3679c2ec32b0000219d304ed2c2e0e284d6d1d669a896509a54eddeb3f9518
-- checkpoint_configuration: sha256:a95ed9c59c53161cb2afa8286d18fa35da6ddab33ad2ab25bcf749d1bdf361db
-- sealed/forecast-inputs.json: sha256:3e98e1e09a75b1972c65f69ef396e69223666bad6d24ef8cdd3b3a066d3cc7d6
-- observed/unwindowed-checkpoint-marginals.json: sha256:9c46216175071a29f0aeb80a32ff74dd3eff03b0ff5eb6f3717cddff9b3e5ebb
-- observed/forecast-observation.json: sha256:ed59cde4501e3b21ba73049a807fb8d187b559dc74878f1673d5ad27dd624f39
namespace GeoLean.OneStrata.R01.LakeOhridChart

set_option maxRecDepth 4096
set_option maxHeartbeats 0

inductive ObservationRole where
  | externalV5Date
  | diatomFocalCount
  deriving DecidableEq

structure Support where
  sectionName : String
  datum : String
  depthMcd : ℚ
  role : ObservationRole
  targetIdentity : String
  measurementSource : String
  deriving DecidableEq

def producerHeight (positiveDownMetres : ℚ) : ℚ := -positiveDownMetres
def ageMa (ageKa : ℚ) : ℚ := ageKa / 1000
def separation (first second : ℚ) : ℚ := |first - second|

def dating : Support :=
  ⟨"ICDP5045-1 (DEEP)", "metres composite depth (mcd)", (13346745999999999 / 50000000000000), .externalV5Date,
    "OH-DP-2669/IENLE001E", "PANGAEA.901053/Montalbano Jonico V5"⟩
def count : Support :=
  ⟨"ICDP5045-1 (DEEP)", "metres composite depth (mcd)", (6686 / 25), .diatomFocalCount,
    "A. granulata [#] (Planktonic, Widespread, Present)", "PANGAEA.934402/ICDP5045-1 (DEEP)"⟩
def shallow : ℚ := (20104900000000001 / 100000000000000)
def deep : ℚ := (28983 / 100)

def censusDepthsCm : List ℕ := [
  97, 225, 349, 479, 607, 735, 861, 987, 1115, 1243, 1371, 1499, 1627, 1771, 1899, 2027, 2155, 2283,
  2411, 2539, 2667, 2795, 2923, 3051, 3179, 3307, 3435, 3563, 3691, 3819, 3947, 4075, 4203, 4331, 4459, 4587,
  4715, 4843, 4971, 5099, 5227, 5357, 5483, 5611, 5739, 5867, 5995, 6123, 6251, 6379, 6507, 6635, 6763, 6891,
  7019, 7147, 7275, 7403, 7531, 7659, 7787, 7915, 8043, 8171, 8299, 8427, 8555, 8683, 8811, 8939, 9067, 9195,
  9323, 9451, 9579, 9707, 9835, 9963, 10091, 10219, 10347, 10475, 10603, 10731, 10859, 10987, 11115, 11243, 11371, 11499,
  11627, 11757, 11883, 12011, 12139, 12267, 12395, 12523, 12651, 12779, 12906, 13035, 13163, 13291, 13419, 13547, 13675, 13803,
  13931, 14059, 14187, 14315, 14443, 14571, 14699, 14827, 14955, 15083, 15211, 15339, 15467, 15595, 15723, 15851, 15979, 16107,
  16235, 16363, 16491, 16619, 16747, 16875, 17003, 17131, 17259, 17387, 17515, 17643, 17771, 17899, 18027, 18155, 18283, 18411,
  18539, 18667, 18795, 18923, 19051, 19179, 19307, 19435, 19563, 19691, 19819, 19947, 20075, 20203, 20331, 20459, 20587, 20715,
  20843, 20971, 21099, 21227, 21355, 21483, 21611, 21739, 21867, 21995, 22123, 22251, 22379, 22507, 22635, 22763, 22891, 23018,
  23147, 23275, 23403, 23531, 23659, 23787, 23915, 24043, 24171, 24299, 24427, 24555, 24683, 24811, 24939, 25067, 25195, 25323,
  25451, 25579, 25707, 25835, 25963, 26104, 26232, 26360, 26488, 26616, 26744, 26872, 27000, 27128, 27256, 27384, 27512, 27640,
  27768, 27896, 28024, 28152, 28280, 28408, 28536, 28664, 28792, 28920, 29048, 29176, 29304, 29432, 29560, 29688, 29816, 29944,
  30072, 30200, 30328, 30456, 30584, 30712, 30840, 30968, 31096, 31224, 31352, 31480, 31608, 31736, 31864, 31992, 32120, 32248,
  32376, 32504, 32632, 32760, 32888, 33016, 33144, 33272, 33400, 33528, 33656, 33784, 33912, 34040, 34168, 34294, 34424, 34552,
  34680, 34808, 34936, 35064, 35192, 35320, 35448, 35576, 35704, 35832, 35960, 36088, 36216, 36344, 36472, 36600, 36728, 36856,
  36984, 37112, 37240, 37368, 37496, 37624, 37752, 37880, 38008, 38136, 38264, 38392, 38520, 38648, 38776, 38904, 39032, 39160,
  39288, 39416, 39544, 39672, 39800, 39928, 40056, 40184, 40312, 40440, 40568, 40696, 40824, 40952, 41080, 41208, 41336, 41464,
  41591, 41720, 41848, 41976, 42104, 42232, 42360, 42488, 42616, 42744, 42872, 43000, 43128, 43256, 43384, 43512, 43640, 43704,
  43773, 43896, 44024, 44152, 44280, 44408, 44536, 44665]

theorem chart_inverse_and_orientation (first second : ℚ) :
    -producerHeight first = first ∧ (producerHeight second < producerHeight first ↔ first < second) := by
  unfold producerHeight
  exact ⟨neg_neg first, neg_lt_neg_iff⟩

theorem same_datum_distinct_roles :
    dating.sectionName = count.sectionName ∧ dating.datum = count.datum ∧
    dating.role ≠ count.role ∧ dating.measurementSource ≠ count.measurementSource ∧
    dating.depthMcd ≠ count.depthMcd := by decide +kernel

theorem exact_producer_target_heights :
    producerHeight dating.depthMcd = (-13346745999999999 / 50000000000000) ∧
    producerHeight count.depthMcd = (-6686 / 25) ∧
    producerHeight deep < producerHeight count.depthMcd ∧
    producerHeight count.depthMcd < producerHeight dating.depthMcd ∧
    producerHeight dating.depthMcd < producerHeight shallow := by decide +kernel

-- The two observed single-precision words are c38577ab and c385b852.
theorem observed_encoding_preserves_distinct_support :
    separation (producerHeight dating.depthMcd) (-8746923 / 32768) < 1 / 50000 ∧
    separation (producerHeight count.depthMcd) (-4381737 / 16384) < 1 / 50000 ∧
    ((-4381737 / 16384) : ℚ) < (-8746923 / 32768) := by decide +kernel

theorem original_support_gap :
    separation dating.depthMcd count.depthMcd = (25254000000001 / 50000000000000) ∧
    separation (producerHeight dating.depthMcd) (producerHeight count.depthMcd) = (25254000000001 / 50000000000000) ∧
    (6654 / 25) < dating.depthMcd ∧ count.depthMcd < (6718 / 25) := by decide +kernel

def censusDepthM (depthCm : ℕ) : ℚ := (depthCm : ℚ) / 100

theorem original_unique_nearby_count :
    censusDepthsCm.length = 350 ∧
    censusDepthsCm.filter (fun depth => decide (separation dating.depthMcd (censusDepthM depth) ≤ (25254000000001 / 50000000000000))) =
      [26744] ∧ censusDepthM 26744 = count.depthMcd := by decide +kernel

theorem fit_age_units_and_checkpoint_spacing :
    ageMa 496 = (62 / 125) ∧
    ageMa 9 = (9 / 1000) ∧
    ageMa (7919 / 10) = (7919 / 10000) ∧
    ageMa (19 / 10) = (19 / 10000) ∧
    ageMa 100 = (1 / 10) := by decide +kernel

/-- The supports carry their distinct observation roles through chart ingress. -/
def admitsSupport (expected observed : Support) : Bool := decide (expected = observed)

theorem admit_exact_refuse_substituted_observation :
    admitsSupport dating dating = true ∧ admitsSupport count count = true ∧
    admitsSupport dating count = false ∧ admitsSupport count dating = false ∧
    admitsSupport count { count with depthMcd := dating.depthMcd } = false := by decide +kernel

#print axioms chart_inverse_and_orientation
#print axioms same_datum_distinct_roles
#print axioms exact_producer_target_heights
#print axioms observed_encoding_preserves_distinct_support
#print axioms original_support_gap
#print axioms original_unique_nearby_count
#print axioms fit_age_units_and_checkpoint_spacing
#print axioms admit_exact_refuse_substituted_observation
end GeoLean.OneStrata.R01.LakeOhridChart
