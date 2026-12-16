module

public import UniqueCFT.Geometry.Kelvin.BallAt
public import UniqueCFT.Analysis.FirstOrderSum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform Taylor control for a smooth nonnegative perturbation.
At a zero of its height the normal does not change at all. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Metric Filter
open scoped Topology

variable {K : Set ℂ} {c : ℂ → ℝ} {b C : ℝ}

def SmallShift (K : Set ℂ) (b : ℝ) (c : ℂ → ℝ) : Prop :=
  ∀ x ∈ K, ∃ v : ℂ, ‖v‖ ≤ b/4 ∧ (c x = 0 → v = 0) ∧
    ∀ y ∈ K, |c y - c x - dot v (y-x)| ≤ ‖y-x‖^2

private theorem smooth_estimate (hc : ContDiff ℝ 2 c) (hk : IsCompact K) (hv : Convex ℝ K) :
    ∃ C : ℝ, 0 ≤ C ∧ FirstOrder c K C := by
  have hd : ContDiff ℝ 1 (fderiv ℝ c) :=
    (contDiff_succ_iff_fderiv (n := 1)).mp (by rw [one_add_one_eq_two]; exact hc) |>.2.2
  obtain ⟨L,hL⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero hv hk
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hd.continuous.continuousOn
  have h0 : 0 ≤ max B (L:ℝ) := L.coe_nonneg.trans (le_max_right _ _)
  refine ⟨_,h0,FirstOrder.of_variation hv h0 (hc.differentiable (by norm_num))
    (fun x hx => (hB x hx).trans (le_max_left _ _)) ?_⟩
  exact fun x hx y hy => (hL.dist_le_mul y hy x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

private def vector (A : ℂ →L[ℝ] ℝ) := Complex.mk (A 1) (A Complex.I)

private theorem dot_vector (A : ℂ →L[ℝ] ℝ) (z : ℂ) : dot (vector A) z = A z := by
  have he : z.re • (1:ℂ) + z.im • Complex.I = z := by
    rw [Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  have hh := congrArg A he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  simp only [dot,vector,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [hh]

private theorem vector_norm (A : ℂ →L[ℝ] ℝ) : ‖vector A‖ ≤ 2*‖A‖ := by
  have h₁ := A.le_opNorm (1:ℂ)
  have h₂ := A.le_opNorm Complex.I
  rw [norm_one,mul_one,Real.norm_eq_abs] at h₁
  rw [Complex.norm_I,mul_one,Real.norm_eq_abs] at h₂
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h₁ h₂)

theorem smallShift_eventually (hc : ContDiff ℝ 2 c) (hp : ∀ x, 0 ≤ c x)
    (hk : IsCompact K) (hv : Convex ℝ K) (hb : 0 < b) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, SmallShift K b (fun z => t*c z) := by
  obtain ⟨C,_,hC⟩ := smooth_estimate hc hk hv
  have ht : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const C
  filter_upwards [self_mem_nhdsWithin,ht.eventually_lt_const one_pos,
    ht.eventually_lt_const (show 0 < b/8 by linarith only [hb])] with t ht h₁ h₂ x hx
  have ht' : 0 < t := ht
  refine ⟨t • vector (fderiv ℝ c x),?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    have hh := (vector_norm _).trans (mul_le_mul_of_nonneg_left (hC.bound x hx) two_pos.le)
    linarith only [mul_le_mul_of_nonneg_left hh ht'.le,h₂]
  · intro hz
    have he := (mul_eq_zero.mp hz).resolve_left ht'.ne'
    have hm : IsLocalMin c x := .of_forall fun y => he.trans_le (hp y)
    rw [hm.fderiv_eq_zero]
    rw [show vector 0 = 0 from rfl,smul_zero]
  intro y hy
  rw [dot_smul_left,dot_vector,←mul_sub,←mul_sub,abs_mul,abs_of_pos ht']
  apply (mul_le_mul_of_nonneg_left (hC.error x hx y hy) ht'.le).trans
  rw [←mul_assoc,dist_eq_norm]
  exact mul_le_of_le_one_left (sq_nonneg _) h₁.le

end UniqueCFT.Geometry.Kelvin
end
