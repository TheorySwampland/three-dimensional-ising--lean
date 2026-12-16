module

public import UniqueCFT.Analysis.Rigidity.Profile.Annulus
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Insert the finite exceptional box into a uniform polynomial
bound. On the radial grid an arbitrary inverse power absorbs the
fixed polynomial loss in a separation estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

theorem small_grid_bound (u : Grid ι → ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, extent z ≤ 8 → u z ≤ M := by
  have hs : {y : Grid ι | ∀ i, y i ∈ Icc (-8:ℤ) 8}.Finite :=
    Set.Finite.pi' fun _ => finite_Icc _ _
  obtain ⟨C,hC⟩ := (hs.image u).bddAbove
  refine ⟨max C 0,le_max_right _ _,fun z hz => le_trans (hC ?_) (le_max_left _ _)⟩
  refine ⟨z,?_,rfl⟩
  intro i
  unfold extent at hz
  have hi : |(z i : ℝ)| ≤ 8 := by
    have hm := norm_le_pi_norm (realPoint z) i
    rw [Real.norm_eq_abs,realPoint] at hm
    linarith only [hm,hz]
  exact_mod_cast abs_le.mp hi

theorem radial_drift {f : Grid ι → V} (h : ∃ Q : ℕ, ∀ p, Control (radial ι) Q p f) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, extent z^d * ‖f z‖ ≤ M := by
  obtain ⟨Q,hQ⟩ := h
  obtain ⟨K,hK,hf⟩ := hQ (d+Q)
  obtain ⟨M,hM,hm⟩ := small_grid_bound (fun z => extent z^d * ‖f z‖)
  refine ⟨max M (K*2^(d+Q)),le_max_of_le_left hM,fun z => ?_⟩
  rcases le_or_gt (extent z) 8 with hz|hz
  · exact (hm z hz).trans (le_max_left _ _)
  apply le_trans _ (le_max_right _ _)
  unfold extent at hz
  have he : 1 ≤ ‖realPoint z‖ := by linarith only [hz]
  have hp := zero_lt_one.trans_le he
  have ht : extent z ≤ 2*‖realPoint z‖ := by unfold extent; linarith only [he]
  have hh : ‖f z‖ ≤ K*extent z^Q/‖realPoint z‖^(d+Q) := hf z he
  refine (mul_le_mul_of_nonneg_left hh (pow_nonneg (extent_pos z).le d)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_left_comm,← pow_add,mul_assoc K,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos z).le ht _) hK

end UniqueCFT.Rigidity.Profile
end
