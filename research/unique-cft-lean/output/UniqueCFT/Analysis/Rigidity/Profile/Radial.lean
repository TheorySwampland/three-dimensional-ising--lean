module

public import UniqueCFT.Analysis.Rigidity.Profile.Derivative
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On an exterior radial band, turn a discrete power bound on the
scaling operator into the corresponding real power bound on the kernel
and an extra inverse length for its derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set

private theorem radial_cost {q D M B r H a : ℝ} (hq : 0 ≤ q) (hd : 0 ≤ D)
    (hm : 0 ≤ M) (ha : 0 < a) (hr : 0 < r) (hH : 0 < H) (hu : r ≤ H*a)
    (he : D*H^q ≤ B) :
    D*M ≤ B*M*a^q*r^(-q) := by
  rw [Real.rpow_neg hr.le,←div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hr _)]
  calc
    _ ≤ D*M*(H*a)^q :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hu hq) (by positivity)
    _ = (D*H^q)*M*a^q := by rw [Real.mul_rpow hH.le ha.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hm) (by positivity)

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] {b : ℕ} {C : V ≃L[ℝ] V}
    {f : Grid ι → V} {q : ℝ}

theorem Scheme.radial_decay (h : Scheme b (radial ι) C f) (hq : 0 ≤ q)
    (ht : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖C.toContinuousLinearMap^n‖*((b:ℝ)^n)^q ≤ D) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point ι, 1 ≤ ‖x‖ →
      ‖kernel b C f x‖ ≤ K*‖x‖^(-q) ∧
      ‖fderiv ℝ (kernel b C f) x‖ ≤ K*‖x‖^(-(q+1)) := by
  obtain ⟨D,hD,hd⟩ := ht
  obtain ⟨M,hM,hm⟩ := h.base_bounds
  have hb := base_pos h.base
  refine ⟨D*M*(b:ℝ)^(q+1),by positivity,fun x hx => ?_⟩
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near hx (base_one h.base)
  rw [pow_succ] at hu
  let H := (b:ℝ)^n
  let y := H⁻¹ • x
  have hp : 0 < H := pow_pos hb _
  have hr := zero_lt_one.trans_le hx
  have hz : ‖y‖ ∈ Icc (1:ℝ) b := by
    rw [show y = H⁻¹ • x from rfl,norm_smul_of_nonneg (inv_pos.mpr hp).le,←div_eq_inv_mul]
    exact ⟨(one_le_div hp).mpr hl,((div_lt_iff₀' hp).mpr hu).le⟩
  have he : H • y = x := smul_inv_smul₀ hp.ne' _
  have hh : 0 < ‖y‖ := zero_lt_one.trans_le hz.1
  obtain ⟨hm₁,hm₂⟩ := hm y hz
  have h₁ := h.scale_iterate (x := y) hh n
  have h₂ := h.derivative_bound hh n
  rw [he] at h₁ h₂
  constructor
  · rw [h₁]
    refine (((C.toContinuousLinearMap^n).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hm₁ (norm_nonneg _))).trans ?_
    exact (radial_cost hq (norm_nonneg _) hM hb hr hp hu.le (hd n)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (base_one h.base).le (le_add_of_nonneg_right zero_le_one))
        (by positivity)) (by positivity))
  have h₃ : ‖C.toContinuousLinearMap^n‖/H*H^(q+1) ≤ D := by
    rw [Real.rpow_add_one hp.ne',div_mul_eq_mul_div,←mul_assoc,mul_div_cancel_right₀ _ hp.ne']
    exact hd n
  refine h₂.trans ?_
  rw [←div_mul_eq_mul_div]
  exact (mul_le_mul_of_nonneg_left hm₂ (by positivity)).trans
    (radial_cost (by positivity) (by positivity) hM hb hr hp hu.le h₃)

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem Scheme.read_decay (h : Scheme b (radial ι) C f) (hq : 0 ≤ q)
    (ht : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖C.toContinuousLinearMap^n‖*((b:ℝ)^n)^q ≤ D)
    (P : V →L[ℝ] W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point ι, 1 ≤ ‖x‖ →
      ‖P (kernel b C f x)‖ ≤ K*‖x‖^(-q) ∧
      ‖fderiv ℝ (fun y => P (kernel b C f y)) x‖ ≤ K*‖x‖^(-(q+1)) := by
  obtain ⟨K,hK,hk⟩ := h.radial_decay hq ht
  refine ⟨‖P‖*K,by positivity,fun x hx => ?_⟩
  have hp : x ∈ (radial ι).region := zero_lt_one.trans_le hx
  have hu := (h.smooth.contDiffAt ((radial ι).region_open.mem_nhds hp)).differentiableAt (by simp)
  have hd := P.hasFDerivAt.comp x hu.hasFDerivAt
  obtain ⟨h₁,h₂⟩ := hk _ hx
  constructor
  · rw [mul_assoc]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _))
  rw [show fderiv ℝ (fun y => P (kernel b C f y)) x =
      P.comp (fderiv ℝ (kernel b C f) x) from hd.fderiv,mul_assoc]
  exact (P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))

end UniqueCFT.Rigidity.Profile
end
