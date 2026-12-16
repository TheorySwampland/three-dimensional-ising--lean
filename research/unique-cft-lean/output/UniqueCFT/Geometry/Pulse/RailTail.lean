module

public import UniqueCFT.Geometry.Pulse.RailCover
import Mathlib.Tactic.Linarith

/-!
Remove a rectangle of horizontal radius and depth `n` from the
unperturbed lower half-plane. Each bounded change in a fixed horizontal
interval misses all sufficiently late tails. Their full developments
also become spacelike to each given compact spacetime test.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric

variable {a L : ℝ} {p q : Point}


def remoteWindow (a : ℝ) (n : ℕ) : Set ℂ :=
  {z | a < z.im ∧ ((n : ℝ) < |z.re| ∨ a + n < z.im)}

def remote (a : ℝ) (n : ℕ) : Set Point := develop (remoteWindow a n)

theorem open_remoteWindow (a : ℝ) (n : ℕ) : IsOpen (remoteWindow a n) := by
  simp only [remoteWindow, ofPred_and, ofPred_or]
  exact (isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt continuous_const Complex.continuous_re.abs).union
      (isOpen_lt continuous_const Complex.continuous_im))

theorem open_remote (a : ℝ) (n : ℕ) : IsOpen (remote a n) :=
  isOpen_develop (open_remoteWindow a n)

theorem remote_anti (a : ℝ) : Antitone (remote a) := by
  intro n m h
  apply develop_mono
  intro z hz
  exact ⟨hz.1, hz.2.imp ((Nat.cast_le.mpr h).trans_lt ·)
    ((add_le_add_right (Nat.cast_le.mpr h) a).trans_lt ·)⟩

theorem shadow_compact_bound {K : Set Point} (hK : IsCompact K) :
    ∃ M : ℝ, ∀ p ∈ K, ∀ z ∈ shadow p, ‖z‖ ≤ M := by
  have hf : Continuous (fun p => ‖position p‖ + |time p|) := by fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨M, fun p hp z hz => ?_⟩
  rw [shadow, mem_closedBall, dist_eq_norm] at hz
  have h := (le_abs_self _).trans (hM p hp)
  exact (norm_le_norm_sub_add _ (position p)).trans (by linarith only [hz, h])

theorem eventually_remote (a : ℝ) {K : Set Point} (hK : IsCompact K) :
    ∀ᶠ n in atTop, ∀ p ∈ K, ∀ q ∈ remote a n, spacelike p q := by
  obtain ⟨M, hM⟩ := shadow_compact_bound hK
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (M + |a|))]
    with n hn
  intro p hp q hq
  apply space_symm
  refine spacelike_of_shadow (U := remoteWindow a n) hq fun z hz => ?_
  apply space_symm
  by_contra he
  have hb := hM p hp _ (mem_shadow.mpr he)
  change M + |a| ≤ (n : ℝ) at hn
  rcases hz.2 with hl | ht
  · linarith only [hl, hn, (Complex.abs_re_le_norm z).trans hb, abs_nonneg a]
  · linarith only [ht, hn, (le_abs_self _).trans ((Complex.abs_im_le_norm z).trans hb),
      neg_le_abs a]

namespace Rails

variable (s : Rails a L)

theorem k_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, s.k x - a ≤ C := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn
    (s.k_cont.sub (continuous_const (y := a))).continuousOn
  refine ⟨max 1 M, zero_lt_one.trans_le (le_max_left _ _), fun x => ?_⟩
  by_cases hx : x ∈ Ioo 0 L
  · exact ((le_abs_self _).trans (hM x (Ioo_subset_Icc_self hx))).trans (le_max_right _ _)
  rw [s.k_out _ hx, sub_self]
  exact zero_le_one.trans (le_max_left _ _)

theorem remote_inside {C : ℝ} {n : ℕ} (hC : 0 < C) (h : ∀ x, s.k x - a ≤ C)
    (hn : L + C ≤ n) : remote a n ⊆ s.lower := by
  refine develop_above (open_remoteWindow a n) (fun _ hz => hz.1) ?_
  intro z hz x
  change 0 < (z.im - a) * (z.im - s.k x) + (z.re - x) ^ 2
  have hq := sub_pos.mpr hz.1
  have hf : z.im - a - C ≤ z.im - s.k x := by linarith only [h x]
  by_cases hx : x ∈ Ioo 0 L
  · rcases hz.2 with hy | hy
    · have hd : C < |z.re - x| := by
        have ht := abs_sub_le z.re x 0
        rw [sub_zero, sub_zero, abs_of_pos hx.1] at ht
        linarith only [ht, hx.2, hy, hn]
      have hh := (sq_lt_sq₀ hC.le (abs_nonneg _)).mpr hd
      rw [sq_abs] at hh
      linarith only [hh, mul_le_mul_of_nonneg_left hf hq.le, sq_nonneg (z.im-a-C/2), sq_nonneg C]
    · exact add_pos_of_pos_of_nonneg (mul_pos hq (by linarith only [s.length, hn, hy, hf]))
        (sq_nonneg _)
  rw [s.k_out _ hx]
  exact add_pos_of_pos_of_nonneg (mul_pos hq hq) (sq_nonneg _)

theorem eventually_remote_inside : ∀ᶠ n in atTop, remote a n ⊆ s.lower := by
  obtain ⟨C, hC, h⟩ := s.k_bound
  exact (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L + C))).mono
    fun _ hn => s.remote_inside hC h hn

end Rails

end UniqueCFT.Geometry.Pulse
end
