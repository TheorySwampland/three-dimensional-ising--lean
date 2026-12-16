module

public import UniqueCFT.Lattice.Report.Radial.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform conversion of a scalar log-ratio discrepancy to the
weighted Banach norm on admissible tables. A fixed finite number of
layers is retained and the common geometric tail is then used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Radial Filter
open scoped Classical Topology ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ} {δ ε : ℝ} {W : Allowed P s} {V : Allowed P t} {a : P.menu.A}

theorem layer_gap (w : Weight) (hd : 0 ≤ δ) (h : ∀ x, dist (W.q a x) (V.q a x) ≤ δ) (n : ℕ) :
    ‖W.radial w a n - V.radial w a n‖ ≤ w.value^n * (2*δ) := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (pow_nonneg w.pos.le _) (mul_nonneg zero_le_two hd))).mpr ?_
  intro y
  rw [Pi.sub_apply,Allowed.radial_apply,Allowed.radial_apply,← mul_sub,norm_mul,
    Real.norm_eq_abs,abs_of_pos (pow_pos w.pos n)]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg w.pos.le _)
  rw [← dist_eq_norm,two_mul]
  cases n with
  | zero => exact (h _).trans (le_add_of_nonneg_right hd)
  | succ n =>
    rw [layer,layer]
    exact (dist_sub_sub_le _ _ _ _).trans (add_le_add (h _) (h _))

theorem uniform_radial (P : Protocol ν p) (w : Weight) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {s t : ℕ} {W : Allowed P s} {V : Allowed P t} {a : P.menu.A},
      (∀ x, dist (W.q a x) (V.q a x) ≤ δ) → dist (W.radial w a) (V.radial w a) ≤ ε := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((P.envelope_limit w).eventually_le_const (half_pos he))
  let δ := ε/(2*w.value^m)
  have hp := pow_pos w.pos m
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,?_⟩
  intro s t W V a h
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le he.le
  intro n
  change ‖W.radial w a n - V.radial w a n‖ ≤ ε
  rcases le_total m n with hn|hn
  · apply (norm_sub_le _ _).trans
    linarith only [W.radial_mem w a n,V.radial_mem w a n,hm n hn]
  exact (layer_gap w hd.le h n).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w.lo.le hn)
      (mul_nonneg zero_le_two hd.le)).trans_eq (by unfold δ; field_simp))

end UniqueCFT.Report.Restart
end
