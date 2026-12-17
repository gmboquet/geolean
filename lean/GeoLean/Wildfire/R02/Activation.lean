import Mathlib.Tactic

/-!
Conditional time and distance bounds for a single advancing fire front.
All time coordinates use one clock in seconds. Distances are metres
along one fixed ray. No empirical coverage or detection law is assumed.
-/

namespace GeoLean.Wildfire.R02.Activation

/-- A flash may have occurred at its earliest admissible instant.
A discovery can fall anywhere within the reported discovery window. -/
def feasible (flashLower iLo iHi dLo dHi waitLo waitHi t : ℚ) : Prop :=
  flashLower ≤ t ∧ iLo ≤ t ∧ t ≤ iHi ∧
    ∃ w, waitLo ≤ w ∧ w ≤ waitHi ∧ dLo ≤ t + w ∧ t + w ≤ dHi

def earliest (flashLower iLo dLo waitHi : ℚ) : ℚ :=
  max iLo (max flashLower (dLo - waitHi))

def latest (iHi dHi waitLo : ℚ) : ℚ := min iHi (dHi - waitLo)

/-- This characterization is sharp when the total delay and reported
time can vary freely subject to their two intervals. A shared clock
or coupled ignition constraint can rule out additional points. -/
theorem discovery_inverse {flashLower iLo iHi dLo dHi waitLo waitHi t : ℚ}
    (report : dLo ≤ dHi) (window : waitLo ≤ waitHi) :
    feasible flashLower iLo iHi dLo dHi waitLo waitHi t ↔
      earliest flashLower iLo dLo waitHi ≤ t ∧ t ≤ latest iHi dHi waitLo := by
  unfold feasible earliest latest
  simp only [max_le_iff, le_min_iff]
  constructor
  · rintro ⟨hf, hl, hu, w, hwl, hwu, hd, he⟩
    exact ⟨⟨hl, hf, by linarith⟩, hu, by linarith⟩
  · rintro ⟨⟨hl, hf, ha⟩, hu, hb⟩
    refine ⟨hf, hl, hu, max waitLo (dLo - t), le_max_left _ _,
      max_le window (by linarith), ?_, ?_⟩
    · have high := le_max_right waitLo (dLo - t)
      linarith
    · have high : max waitLo (dLo - t) ≤ dHi - t :=
        max_le (by linarith) (by linarith)
      linarith

theorem lead_for_all {flashLower iLo iHi dLo dHi waitLo waitHi delivered required : ℚ}
    (report : dLo ≤ dHi) (window : waitLo ≤ waitHi)
    (nonempty : earliest flashLower iLo dLo waitHi ≤ latest iHi dHi waitLo) :
    (∀ t, feasible flashLower iLo iHi dLo dHi waitLo waitHi t →
      required ≤ t - delivered) ↔
    required ≤ earliest flashLower iLo dLo waitHi - delivered := by
  constructor
  · intro all
    exact all _ ((discovery_inverse report window).2 ⟨le_rfl, nonempty⟩)
  · intro h t ht
    have lo := ((discovery_inverse report window).1 ht).1
    linarith

/-- Runtime form of elapsed time measured only from issue onward. -/
def available (issue finish activation : ℚ) : ℚ :=
  if finish ≤ activation then 0
  else if activation ≤ issue then finish - issue else finish - activation

theorem available_formula {issue finish : ℚ} (h : issue ≤ finish) (a : ℚ) :
    available issue finish a = max 0 (finish - max issue a) := by
  unfold available
  split
  · rename_i ha
    have hx : finish ≤ max issue a := ha.trans (le_max_right _ _)
    exact (max_eq_left (sub_nonpos.mpr hx)).symm
  · rename_i ha
    split
    · rename_i hb
      rw [max_eq_left hb, max_eq_right (sub_nonneg.mpr h)]
    · rename_i hb
      rw [max_eq_right (le_of_not_ge hb), max_eq_right (sub_nonneg.mpr (le_of_not_ge ha))]

theorem available_antitone {issue finish a b : ℚ}
    (h : issue ≤ finish) (order : a ≤ b) :
    available issue finish b ≤ available issue finish a := by
  rw [available_formula h, available_formula h]
  exact max_le_max le_rfl (sub_le_sub_left (max_le_max le_rfl order) _)

def reach (issue finish dry ignition hold moisture : ℚ) : ℚ :=
  available issue finish (ignition + hold) * dry * (1 - moisture)

theorem later_wetter {issue finish dry i₀ i₁ h₀ h₁ m₀ m₁ : ℚ}
    (clock : issue ≤ finish) (rate : 0 ≤ dry)
    (time : i₀ + h₀ ≤ i₁ + h₁) (wet : m₀ ≤ m₁) (saturated : m₁ ≤ 1) :
    reach issue finish dry i₁ h₁ m₁ ≤ reach issue finish dry i₀ h₀ m₀ := by
  unfold reach
  have active : 0 ≤ available issue finish (i₀ + h₀) := by
    rw [available_formula clock]
    exact le_max_left _ _
  exact mul_le_mul (mul_le_mul_of_nonneg_right (available_antitone clock time) rate)
    (sub_le_sub_left wet 1) (sub_nonneg.mpr saturated) (mul_nonneg active rate)

/-- No independence between moisture, ignition and holdover is needed.
The corners need not be attainable together for the enclosure. -/
theorem reach_band {issue finish dry iLo i iHi hLo h hHi mLo m mHi : ℚ}
    (clock : issue ≤ finish) (rate : 0 ≤ dry)
    (ign : iLo ≤ i ∧ i ≤ iHi) (lag : hLo ≤ h ∧ h ≤ hHi)
    (moisture : mLo ≤ m ∧ m ≤ mHi) (cap : mHi ≤ 1) :
    reach issue finish dry iHi hHi mHi ≤ reach issue finish dry i h m ∧
    reach issue finish dry i h m ≤ reach issue finish dry iLo hLo mLo :=
  ⟨later_wetter clock rate (add_le_add ign.2 lag.2) moisture.2 cap,
   later_wetter clock rate (add_le_add ign.1 lag.1) moisture.1 (moisture.2.trans cap)⟩

theorem active_sound {near realized location center radius : ℚ}
    (distance : location ≤ center + radius) (bound : near ≤ realized)
    (active : center + radius ≤ near ∧ 0 < near) :
    location ≤ realized ∧ 0 < realized :=
  ⟨distance.trans (active.1.trans bound), active.2.trans_le bound⟩

theorem clear_sound {far realized location center radius : ℚ}
    (distance : center - radius ≤ location) (bound : realized ≤ far)
    (clear : far < center - radius) : realized < location :=
  lt_of_le_of_lt bound (clear.trans_le distance)

/-- The constructed two histories have the same emergence, discovery
and front. One lead clears five minutes and the other fails. -/
theorem same_front_distinct_lead :
    feasible 900 900 2600 2800 2800 1200 1800 1000 ∧
    feasible 900 900 2600 2800 2800 1200 1800 1600 ∧
    (∀ finish : ℚ, reach 0 finish (1/4) 1000 1200 (1/5) =
        reach 0 finish (1/4) 1600 600 (1/5)) ∧
    (1000 : ℚ) - 850 < 300 ∧ 300 ≤ (1600 : ℚ) - 850 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, 1800, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num, by norm_num, 1200, by norm_num,
      by norm_num, by norm_num, by norm_num⟩
  · intro finish
    norm_num [reach]

end GeoLean.Wildfire.R02.Activation
