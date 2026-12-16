module

public import UniqueCFT.Entropy.Loop.Fillet.Weight
public import UniqueCFT.Entropy.Loop.ForceDeficit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Split the radial work into a horizontal force and the deficit
weight on the circular arc. The tangency is included exactly once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

def radiusWork (s β : ℝ) (j : ℝ → ℝ) :=
  s*(∫ φ in Ioc 0 β, (1-cos φ)*j (rise s φ)) +
    tan (β/2)*(∫ y in Ioi (rise s β), j y)

variable {s β : ℝ} {i j : ℝ → ℝ}

theorem fillet_weight_mass (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    (∫ φ in Ioc 0 β, filletWeight β φ) = 2*tan (β/2)-β := by
  have hi : IntervalIntegrable (fun _ => (1 : ℝ)) volume 0 β := intervalIntegrable_const
  have hc := continuous_cos.intervalIntegrable (μ := volume) 0 β
  have hs := continuous_sin.intervalIntegrable (μ := volume) 0 β
  have he : sin β + tan (β/2)*(1-cos β) = 2*tan (β/2) := by
    rw [cos_half_ratio hb,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
    field_simp
    ring
  rw [← intervalIntegral.integral_of_le hb.1.le]
  unfold filletWeight
  rw [intervalIntegral.integral_add (hc.sub hi) (hs.const_mul _),
    intervalIntegral.integral_sub hc hi,intervalIntegral.integral_const_mul,
    integral_cos,integral_sin,intervalIntegral.integral_const,cos_zero,sin_zero,smul_eq_mul]
  linarith only [he]

theorem radiusWork_sub (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hi : IntegrableOn i (Ioi 0)) (hj : IntegrableOn j (Ioi 0)) :
    radiusWork s β (fun y => i y - j y) = radiusWork s β i - radiusWork s β j := by
  have ht := Ioi_subset_Ioi (rise_nonneg hs.le β)
  unfold radiusWork
  simp only [← integral_const_mul, mul_sub]
  rw [integral_sub (rise_weight_integrable hs hb hi) (rise_weight_integrable hs hb hj),
    integral_sub ((hi.mono_set ht).const_mul _) ((hj.mono_set ht).const_mul _)]
  ring

theorem radiusWork_split (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hi : IntegrableOn i (Ioi 0)) :
    radiusWork s β i = tan (β/2)*(∫ y in Ioi 0, i y) -
      s*(∫ φ in Ioc 0 β, filletWeight β φ * i (rise s φ)) := by
  have h₁ : IntegrableOn i (Ioc 0 (rise s β)) := hi.mono_set Ioc_subset_Ioi_self
  have h₂ := hi.mono_set (Ioi_subset_Ioi (rise_nonneg hs.le β))
  have h₃ := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂
  rw [Ioc_union_Ioi_eq_Ioi (rise_nonneg hs.le β)] at h₃
  obtain ⟨hj,he⟩ := rise_integral hs hb i
  have hw : s*(∫ φ in Ioc 0 β, filletWeight β φ * i (rise s φ)) =
      tan (β/2)*(∫ y in Ioc 0 (rise s β), i y) -
      s*(∫ φ in Ioc 0 β, (1-cos φ)*i (rise s φ)) := by
    rw [he,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_sub ((hj.mp h₁).const_mul _) (rise_weight_integrable hs hb hi)]
    exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => by unfold filletWeight; ring
  rw [radiusWork,h₃,hw]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
