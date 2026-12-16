module

public import UniqueCFT.Conformal.Radial.Mode
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Eigenvectors at time one are simultaneous radial modes. A positive
square root is forced at each dyadic time by strict positivity. Strong
continuity fills all other times without choosing a logarithm operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] H} {b : ℝ} {x : H}

private theorem eigen_positive (hp : 0 < ⟪A x,x⟫) (h : A x = b • x) : 0 < b := by
  rw [h,real_inner_smul_left,real_inner_self_eq_norm_sq] at hp
  exact pos_of_mul_pos_left hp (sq_nonneg _)

private theorem positive_root (hp : ∀ y, y ≠ 0 → 0 < ⟪A y,y⟫)
    (hb : 0 < b) (he : A (A x) = (b*b) • x) : A x = b • x := by
  apply sub_eq_zero.mp
  by_contra hn
  have hy : A (A x - b • x) = (-b) • (A x - b • x) := by
    rw [map_sub,he,map_smul,mul_smul,neg_smul,smul_sub,neg_sub]
  exact (neg_nonpos.mpr hb.le).not_gt (eigen_positive (hp _ hn) hy)

private theorem eigen_le (hA : ‖A‖ ≤ 1) (hb : 0 < b) (hx : x ≠ 0) (h : A x = b • x) :
    b ≤ 1 := by
  have hh := A.le_of_opNorm_le hA x
  rw [h,norm_smul,Real.norm_eq_abs,abs_of_pos hb] at hh
  exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hx)
end

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d t : ℝ} {x : Space μ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ hcf

private theorem half_mode (ht : 0 ≤ t)
    (h : S hcf.1 t x = exp (-t*d) • x) :
    S hcf.1 (t/2) x = exp (-(t/2)*d) • x := by
  let A := S hcf.1 (t/2)
  let c := exp (-(t/2)*d)
  have hp : 0 ≤ t/2 := div_nonneg ht zero_le_two
  have he : A (A x) = (c*c) • x := by
    rw [show A (A x) = S hcf.1 (t/2+t/2) x from (S_add_apply hμ hcf hp hp _).symm,
      add_halves,h]
    unfold c
    rw [← Real.exp_add,show -(t/2)*d + -(t/2)*d = -t*d by ring]
  exact positive_root (fun _ hy => S_positive hμ hcf hp hy) (exp_pos _) he

private theorem dyadic (h : S hcf.1 1 x = exp (-d) • x) (n m : ℕ) :
    S hcf.1 ((m:ℝ)/2^n) x = exp (-((m:ℝ)/2^n)*d) • x := by
  have hu (k : ℕ) : S hcf.1 (1/2^k) x = exp (-(1/2^k)*d) • x := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ,← div_div]
      exact half_mode hμ hcf (by positivity) ih
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_div,S_add_apply hμ hcf (by positivity) (by positivity),
      hu,map_smul,ih,smul_smul,← Real.exp_add]
    congr 2
    ring

theorem mode_of_one (h : S hcf.1 1 x = exp (-d) • x) : Mode hcf.1 d x := by
  intro t ht
  have hl : Tendsto (fun n : ℕ => (⌊t * 2^n⌋₊:ℝ)/2^n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hr : Continuous (fun s : ℝ => exp (-s*d) • x) := by fun_prop
  exact tendsto_nhds_unique_of_eventuallyEq
    (((S_continuous hcf.1 x).tendsto _).comp hl) ((hr.tendsto _).comp hl)
    (Eventually.of_forall fun n => dyadic hμ hcf h n _)

theorem eigen_bounds {b : ℝ} (hx : x ≠ 0) (h : S hcf.1 1 x = b • x) :
    0 < b ∧ b ≤ 1 := by
  have hb := eigen_positive (S_positive hμ hcf zero_le_one hx) h
  exact ⟨hb,eigen_le (S_contract hcf.1 1) hb hx h⟩

end UniqueCFT.Radial
end
