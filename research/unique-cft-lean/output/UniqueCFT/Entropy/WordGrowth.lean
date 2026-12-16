module

public import UniqueCFT.Entropy.WordBlock
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subcubic growth kills both swap coefficients

Only the two differences computed in the block identities need a bound.
A uniform quadratic bound for complete horizontal paths suffices.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

open Filter Asymptotics Topology

variable {J : PulseWord → ℝ}

/-- The cost is little-oh of the cube of the block parameter. -/
abbrev Subcubic (f : ℕ → ℝ) : Prop := f =o[atTop] fun m : ℕ => (m : ℝ) ^ 3

/-- The two growth tests for the square and rectangular exchanges. -/
structure Growth (J : PulseWord → ℝ) : Prop where
  square : Subcubic (fun m =>
    J (mirror (X m ++ Y m)) - J (mirror (Y m ++ X m)))
  rectangle : Subcubic (fun m =>
    J (mirror (X (2 * m) ++ Y (2 * m))) - J (mirror (X m ++ Y (2 * m) ++ X m)))

theorem Growth.of_subcubic
    (hs : Subcubic (fun m => J (mirror (X m ++ Y m))))
    (hs' : Subcubic (fun m => J (mirror (Y m ++ X m))))
    (hr : Subcubic (fun m => J (mirror (X (2 * m) ++ Y (2 * m)))))
    (hr' : Subcubic (fun m => J (mirror (X m ++ Y (2 * m) ++ X m)))) :
    Growth J := ⟨hs.sub hs', hr.sub hr'⟩

/-- A sufficient bound with the cutoff on the total length. -/
def Quadratic (J : PulseWord → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ w : PulseWord,
    Pure w → N ≤ w.length → |J w| ≤ C * (w.length : ℝ) ^ 2

theorem Quadratic.subcubic (h : Quadratic J) (w : ℕ → PulseWord)
    {k : ℕ} (hk : 0 < k) (hl : ∀ m, (w m).length = k * m)
    (hp : ∀ m, Pure (w m)) : Subcubic (fun m => J (w m)) := by
  obtain ⟨C, N, h⟩ := h
  have ho : (fun m => J (w m)) =O[atTop] fun m : ℕ => (m : ℝ) ^ 2 := by
    apply IsBigO.of_bound (C * (k : ℝ) ^ 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    have hN : N ≤ (w m).length := by
      rw [hl]
      exact hm.trans (Nat.le_mul_of_pos_left m hk)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (m : ℝ))]
    refine (h _ (hp m) hN).trans_eq ?_
    rw [hl, Nat.cast_mul]
    ring
  exact ho.trans_isLittleO ((isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (by decide : 2 < 3)).comp_tendsto
    tendsto_natCast_atTop_atTop)

theorem Quadratic.growth (h : Quadratic J) : Growth J := by
  apply Growth.of_subcubic
  · apply h.subcubic _ (by decide : 0 < 4)
    · intro m; simp [mirror, X, Y]; omega
    · intro m; apply pure_mirror; simp [charge, X, Y, List.count_replicate]
  · apply h.subcubic _ (by decide : 0 < 4)
    · intro m; simp [mirror, X, Y]; omega
    · intro m; apply pure_mirror; simp [charge, X, Y, List.count_replicate]
  · apply h.subcubic _ (by decide : 0 < 8)
    · intro m; simp [mirror, X, Y]; omega
    · intro m; apply pure_mirror; simp [charge, X, Y, List.count_replicate]
  · apply h.subcubic _ (by decide : 0 < 8)
    · intro m; simp [mirror, X, Y]; omega
    · intro m; apply pure_mirror; simp [charge, X, Y, List.count_replicate]; ring

theorem Subcubic.coeff_zero {f : ℕ → ℝ} (h : Subcubic f)
    {a : ℝ} (e : ∀ m : ℕ, f m = (m : ℝ) ^ 3 * a) : a = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds h.tendsto_div_nhds_zero ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (m : ℝ) ^ 3 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne')
  rw [e, mul_comm, mul_div_cancel_right₀ _ hm']

theorem Locality.slopes_zero (h : Locality J) (g : Growth J) :
    slope J true = 0 ∧ slope J false = 0 := by
  have hs := g.square.coeff_zero h.square
  have hr := g.rectangle.coeff_zero h.rectangle
  constructor <;> linarith only [hs, hr]

theorem Locality.swapCost_zero (h : Locality J) (g : Growth J) (w : PulseWord) :
    swapCost J w = 0 := by
  obtain ⟨ha, hb⟩ := h.slopes_zero g
  simp [h.swapCost_affine, ha, hb]

/-- The score of a balanced palindrome is independent of the ordering of
the first half. -/
theorem Locality.mirror_eq (h : Locality J) (g : Growth J) {u v : PulseWord}
    (hu : charge u = 0) (hv : charge v = 0)
    (hx : u.count true = v.count true) (hy : u.count false = v.count false) :
    J (mirror u) = J (mirror v) := by
  rw [← score_eq J hu, ← score_eq J hv]
  refine eq_of_counts (score J) (fun a b => sub_eq_zero.mp ?_) hx hy
  exact (h.score_xy a b).trans (h.swapCost_zero g _)

end UniqueCFT.Entropy.PulseWord
end
