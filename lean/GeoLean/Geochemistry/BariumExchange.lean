import GeoLean.Hydrogeology.SoluteTransport

/-! A single contact between a specified feed water and initially
equilibrated sediment. The bound is independent of exchange capacity. -/
namespace GeoLean.Geochemistry.BariumExchange

/-- A site fraction cannot exceed both the previous fraction and the
fraction evaluated at the incoming mobile concentration. -/
theorem site_ceiling {c e₀ a m f limit : ℝ}
    (capacity : 0 ≤ c) (factor : 0 ≤ f) (old : e₀ ≤ limit)
    (feed : a * f ≤ limit) (balance : m + c * (m * f) = a + c * e₀) :
    m * f ≤ limit := by
  by_contra! excess
  have depletion : m ≤ a := by
    linarith [mul_le_mul_of_nonneg_left (old.trans excess.le) capacity]
  exact excess.not_ge ((mul_le_mul_of_nonneg_right depletion factor).trans feed)

/-- Variables in mol per kg water, exchange capacity in equivalents per kg
water. u and t are initial and final E_Na / a_Na. Calcium and magnesium
may be supplied arbitrarily subject to the anion charge ceiling. -/
structure Contact where
  u : ℝ
  t : ℝ
  cap : ℝ
  h₀ : ℝ
  h : ℝ
  naIn : ℝ
  baIn : ℝ
  na : ℝ
  k : ℝ
  ca : ℝ
  mg : ℝ
  ba : ℝ
  tic : ℝ
  hu : 0 ≤ u
  ht : 0 ≤ t
  hc : 0 ≤ cap
  hinit : 0 ≤ h₀
  acid : h ≤ 0.00001
  hca : 0 ≤ ca
  hmg : 0 ≤ mg
  sodium : naIn ≤ 0.043
  barium : baIn ≤ 0.000199
  initial : h₀ * u + 0.0016 * u + 0.000113 * (u * 5) +
    0.00137 * (u * 5 / 2)^2 + 0.000874 * (u * 5 / 3)^2 +
    0.00000081 * (u * 5)^2 = 1
  sites : h * t + na * t + k * (t * 5) + ca * (t * 5 / 2)^2 +
    mg * (t * 5 / 3)^2 + ba * (t * 5)^2 = 1
  sodiumBalance : na + cap * (na * t) = naIn + cap * (0.0016 * u)
  potassiumBalance : k + cap * (k * (t * 5)) =
    0.000113 + cap * (0.000113 * (u * 5))
  bariumBalance : ba + cap / 2 * (ba * (t * 5)^2) =
    baIn + cap / 2 * (0.00000081 * (u * 5)^2)
  charge : 2 * (ca + mg) ≤ 0.05 + 2 * tic

/-- If barium reaches a specified level, displacement from sites would
force t below r. The bounded charge then leaves some sites unoccupied. -/
theorem charge_ceiling (p : Contact) {r peak carbon : ℝ}
    (hr : 0 < r) (small : r ≤ 0.6) (enriched : 0.000199 < peak)
    (displace : 0.00000081 * 9.45^2 < peak * r^2)
    (gap : 0.034 + (0.025 + carbon) * (r * 5 / 2)^2 < 1)
    (budget : p.tic ≤ carbon) : p.ba < peak := by
  have uMax : p.u ≤ 9.45 := by
    by_contra! hu
    have hs : 9.45^2 ≤ p.u^2 := by nlinarith
    linarith only [p.initial, mul_nonneg p.hinit p.hu, hu, hs]
  by_contra! hb
  have less : p.ba * (p.t * 5)^2 ≤ 0.00000081 * (p.u * 5)^2 := by
    by_contra! large
    linarith only [p.bariumBalance, p.barium, enriched, hb,
      mul_le_mul_of_nonneg_left large.le (div_nonneg p.hc (by norm_num : (0:ℝ) ≤ 2))]
  have uSq : p.u^2 ≤ 9.45^2 := by nlinarith [p.hu]
  have tMax : p.t ≤ r := by
    by_contra! above
    have rSq : r^2 ≤ p.t^2 := by nlinarith
    have hp : 0 ≤ peak := by linarith
    linarith only [less, uSq, displace, mul_le_mul_of_nonneg_left rSq hp,
      mul_le_mul_of_nonneg_right hb (sq_nonneg p.t)]
  have short := tMax.trans small
  have Na : p.na * p.t ≤ 0.026 := by
    apply site_ceiling p.hc p.ht _ _ p.sodiumBalance
    · linarith
    · linarith [mul_le_mul_of_nonneg_right p.sodium p.ht]
  have K : p.k * (p.t * 5) ≤ 0.006 := by
    apply site_ceiling p.hc (by linarith [p.ht]) _ _ p.potassiumBalance
    · linarith
    · linarith
  have H : p.h * p.t ≤ 0.00001 := by
    linarith [mul_le_mul_of_nonneg_right p.acid p.ht]
  have Ba : p.ba * (p.t * 5)^2 ≤ 0.00181 := by linarith
  have Ca : (p.t * 5 / 2)^2 ≤ (r * 5 / 2)^2 := by nlinarith [p.ht]
  have Mg : (p.t * 5 / 3)^2 ≤ (r * 5 / 2)^2 := by nlinarith [p.ht]
  have total : p.ca + p.mg ≤ 0.025 + carbon := by linarith [p.charge]
  linarith only [p.sites, H, K, Na, Ba, gap, mul_le_mul_of_nonneg_left Ca p.hca,
    mul_le_mul_of_nonneg_left Mg p.hmg,
    mul_le_mul_of_nonneg_right total (sq_nonneg (r * 5 / 2))]

/-- A lower edge of 1.15 mmol/kg allows rounding of a 1.2 mmol/kg peak. -/
theorem rounded_peak_requires_carbon (p : Contact) (peak : 0.00115 ≤ p.ba) :
    2.4 < p.tic := by
  by_contra! h
  exact peak.not_gt (charge_ceiling p (r := 0.251) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h)

/-- Explicit conditional reading of the text's TIC scale. -/
theorem carbon_limited_barium (p : Contact) (h : p.tic ≤ 1.1) :
    p.ba < 0.00056 := by
  exact charge_ceiling p (r := 0.36) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h

end GeoLean.Geochemistry.BariumExchange
