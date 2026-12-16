module

public import IsingI.Wired.Layer
import NonGaussianQFT.Sliding.Actual

/-! A fixed shift down the dyadic scales makes the total layer width
smaller than the radius of the original bubble record. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit Record Filter
open scoped Topology

/-- The sliding infrared estimate says that radius divided by susceptibility
mass is increasing up to a uniform factor. -/
theorem exists_radius_div_mass_comparison (ν : CriticalState) :
    ∃ A : ℝ, 0 < A ∧ ∀ s r : ℕ, 0 < s → s ≤ r →
      (s : ℝ) / mass ν s ≤ A * ((r : ℝ) / mass ν r) := by
  obtain ⟨K, hK, hir⟩ := ν.selectionSlidingInfrared
  refine ⟨K^2, by positivity, ?_⟩
  intro s r hs hsr
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr (hs.trans_le hsr)
  have hχs := ν.boxSusceptibility_pos s
  have hχr := ν.boxSusceptibility_pos r
  have hsquare := pow_le_pow_left₀ (by positivity) (hir r s hs hsr) 2
  unfold mass
  field_simp at hsquare ⊢
  linarith only [hsquare]

/-- At a record 2^(m+l), the contribution from radius 2^m is at most a
constant times the record radius times the geometric factor (1/2)^(δl). -/
theorem exists_wiredCost_record_bound (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m l : ℕ, IsBubbleRecord ν δ (2^(m+l)) →
      wiredCost ν (2^m) ≤ ((1/2 : ℝ)^δ)^l * C * ((2^(m+l) : ℕ) : ℝ) := by
  obtain ⟨A, hA, hcomp⟩ := exists_radius_div_mass_comparison ν
  obtain ⟨B, hB, hb⟩ := exists_bubble_bound_of_bubbleRecord ν hδ
  refine ⟨A * B, by positivity, ?_⟩
  intro m l hrec
  let r := 2^(m+l)
  let s := 2^m
  have hr : 0 < r := hrec.pos
  have hs : 0 < s := by unfold s; positivity
  have hsr : s ≤ r := Nat.pow_le_pow_right (by decide) (Nat.le_add_right m l)
  have hratio : ((2 : ℝ)^m / (r : ℝ))^δ = ((1/2 : ℝ)^δ)^l := by
    have hx : (2 : ℝ)^m / (r : ℝ) = (1/2 : ℝ)^l := by
      unfold r
      push_cast
      rw [pow_add, div_pow, one_pow]
      field_simp
    rw [hx, ← Real.rpow_natCast_mul (by norm_num), mul_comm _ δ,
      Real.rpow_mul_natCast (by norm_num)]
  have hb' : bubble ν r ≤ B * mass ν r := by
    rw [mass, ← mul_div_assoc]
    exact hb r hrec
  have hbubble : bubble ν s ≤ ((1/2 : ℝ)^δ)^l * (B * mass ν r) := by
    rw [← hratio]
    exact (hrec.bound m hsr).trans (mul_le_mul_of_nonneg_left hb' (by positivity))
  have hm := mass_pos ν hr
  calc
    _ = ((s : ℝ) / mass ν s) * bubble ν s := by unfold wiredCost s; ring
    _ ≤ A * ((r : ℝ) / mass ν r) * (((1/2 : ℝ)^δ)^l * (B * mass ν r)) :=
      mul_le_mul (hcomp s r hs hsr) hbubble (bubble_nonneg ν s) (by positivity)
    _ = ((1/2 : ℝ)^δ)^l * (A * B) * (r : ℝ) := by field_simp

/-- Accumulate the scale contributions backwards from the record. Removing
the last term increases the dyadic gap by one and gains a geometric factor. -/
theorem exists_wiredTime_record_bound (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m l : ℕ, IsBubbleRecord ν δ (2^(m+l)) →
      (1 - (1/2 : ℝ)^δ) * wiredTime ν m ≤
        ((1/2 : ℝ)^δ)^l * C * ((2^(m+l) : ℕ) : ℝ) := by
  obtain ⟨C, hC, hc⟩ := exists_wiredCost_record_bound ν hδ
  have hq : (1 / 2 : ℝ)^δ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  refine ⟨C, hC, ?_⟩
  intro m
  induction m with
  | zero =>
    intro l hrec
    have ht : wiredTime ν 0 = wiredCost ν (2^0) := by simp [wiredTime]
    rw [ht]
    refine (mul_le_of_le_one_left (wiredCost_pos ν (by positivity)).le ?_).trans (hc 0 l hrec)
    exact sub_le_self _ (by positivity)
  | succ m ih =>
    intro l hrec
    have he : m + (l+1) = (m+1) + l := by omega
    have hprev := ih (l+1) (by rw [he]; exact hrec)
    rw [he, pow_succ] at hprev
    have hlast := mul_le_mul_of_nonneg_left (hc (m+1) l hrec) (sub_nonneg.mpr hq.le)
    rw [wiredTime_succ, mul_add]
    linarith only [hprev, hlast]

/-- Choose the dyadic shift once for the entire collection of records.
The rounded depth is still at most the integer record radius. -/
theorem exists_wiredTime_shift (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ)
    {D : ℝ} (hD : 0 < D) :
    ∃ l : ℕ, ∀ m : ℕ, IsBubbleRecord ν δ (2^(m+l)) →
      ⌈D * wiredTime ν m⌉₊ ≤ 2^(m+l) := by
  obtain ⟨C, hC, ht⟩ := exists_wiredTime_record_bound ν hδ
  let q := (1 / 2 : ℝ)^δ
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hδ
  have hq' : 0 < 1 - q := sub_pos.mpr hq
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ q by unfold q; positivity) hq
  obtain ⟨l, hl⟩ := (hlim.eventually (eventually_lt_nhds
    (show 0 < (1-q) / (D*C) by positivity))).exists
  have hsmall : q^l * (D*C) ≤ 1-q := (le_div_iff₀ (by positivity)).mp hl.le
  refine ⟨l, fun m hrec => Nat.ceil_le.mpr ?_⟩
  apply (mul_le_mul_iff_right₀ hq').mp
  calc
    _ = D * ((1-q) * wiredTime ν m) := by ring
    _ ≤ D * (q^l * C * ((2^(m+l) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (ht m l hrec) hD.le
    _ = q^l * (D*C) * ((2^(m+l) : ℕ) : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)

end IsingI
end
