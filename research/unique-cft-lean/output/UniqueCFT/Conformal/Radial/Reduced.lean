module

public import UniqueCFT.Conformal.Radial.Level
public import UniqueCFT.Conformal.Radial.Essential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A reduced radial inverse acts by scalar division on every
coordinate, with zero at resonance. Positive-time smoothing gives a
uniform bound on bounded inputs in addition to its Hilbert bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {G : Space μ →L[ℝ] Space μ}

include hμ in
theorem inverse_component (ht : 0 < t)
    (hr : ∀ x, S hcf.1 t (G x) - exp (-t*d) • G x = x - component hcf.1 d x)
    (hz : ∀ x, component hcf.1 d (G x) = 0)
    (e : ℝ) (x : Space μ) :
    component hcf.1 e (G x) =
      (exp (-t*e) - exp (-t*d))⁻¹ • component hcf.1 e x := by
  by_cases he : e = d
  · rw [he,hz,sub_self,inv_zero,zero_smul]
  have hn : exp (-t*e) - exp (-t*d) ≠ 0 :=
    sub_ne_zero.mpr (fun eq => he (mul_left_cancel₀ (neg_ne_zero.mpr ht.ne')
      (Real.exp_injective eq)))
  have h := congrArg (component hcf.1 e) (hr x)
  rw [map_sub,map_sub,map_smul,component_scale hμ hcf e ht.le,
    component_other hμ hcf (component_mode hμ hcf d x) he,sub_zero] at h
  have hu := (sub_smul (exp (-t*e)) (exp (-t*d)) (component hcf.1 e (G x))).trans h
  exact (inv_smul_smul₀ hn (component hcf.1 e (G x))).symm.trans
    (congrArg ((exp (-t*e)-exp (-t*d))⁻¹ • ·) hu)

include hμ in
theorem inverse_essential (ht : 0 < t)
    (hr : ∀ x, S hcf.1 t (G x) - exp (-t*d) • G x = x - component hcf.1 d x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space μ, ∀ A : ℝ, 0 ≤ A → Essential x A → Essential (G x) (C*A) := by
  obtain ⟨B,hB,hb⟩ := S_bound hμ hcf.1 ht
  obtain ⟨D,hD,hd⟩ := mode_bound hμ hcf.1 d
  refine ⟨(exp (-t*d))⁻¹*(B*‖G‖+(1+D)),by positivity,fun x A hA hx => ?_⟩
  have hy := hx.norm_le hA
  have hs : Essential (S hcf.1 t (G x)) (B*‖G x‖) := hb _
  have hp := hd _ (component_mode hμ hcf d x)
  have hf := hs.sub (hx.sub hp)
  rw [← hr x,sub_sub_cancel] at hf
  have hw := Essential.unsmul (exp_pos _) hf
  refine hw.mono ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (exp_pos _)).le
  have hg := (G.le_opNorm x).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  have hc := (component hcf.1 d).le_of_opNorm_le (component_bound hcf.1 d) x
  rw [one_mul] at hc
  rw [add_mul,mul_assoc,add_mul,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hg hB.le)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hc.trans hy) hD.le))

end UniqueCFT.Radial
end
