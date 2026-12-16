module

public import UniqueCFT.Selection.Inner.Polygon.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-step absorption of the slope moment. Its self-contribution
uses only half of the mass; the singular remainder integrates with an
explicit factor two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Filter Set MeasureTheory Real
open scoped Topology


variable {γ A B D S v : ℝ} {j : ℝ → ℝ}

theorem slopeMoment_le (hγ : 0 < γ)
    (hi : IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1))
    (hj : ∀ u ∈ Ioc (0 : ℝ) 1, j u ≤ A + B * u ^ (-(γ/2))) :
    slopeMoment γ j ≤ A + 2*B := by
  have hh := half_pos hγ
  have h₁ := ((integrable_power (show -1 < γ-1 by linarith only [hγ]) zero_le_one).const_mul
    γ).mul_const A
  have h₂ := ((integrable_power (show -1 < γ/2-1 by linarith only [hh]) zero_le_one).const_mul
    (γ/2)).mul_const (2*B)
  refine (integral_mono_ae hi (h₁.add h₂) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    refine (mul_le_mul_of_nonneg_left (hj u hu)
      (mul_nonneg hγ.le (rpow_nonneg hu.1.le (γ-1)))).trans_eq ?_
    have he : u ^ (γ/2-1) = u ^ (γ-1) * u ^ (-(γ/2)) := by
      rw [← Real.rpow_add hu.1]
      congr 1
      ring
    simp only [Pi.add_apply, he]
    ring
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_mul_const, integral_mul_const,
      integral_power_density hγ zero_le_one, integral_power_density hh zero_le_one,
      one_rpow, one_rpow, one_mul, one_mul]

theorem slopeMoment_absorb (hγ : 0 < γ) (hD : 0 ≤ D)
    (hi : IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1))
    (hj : ∀ u ∈ Ioc (0 : ℝ) 1,
      j u ≤ (1 + slopeMoment γ j + S)/2 + D * S * u ^ (-(γ/2))) :
    slopeMoment γ j ≤ (1+4*D) * (1+S) := by
  linarith only [slopeMoment_le hγ hi hj, hD]

theorem integral_le_moment (hγ : 0 < γ) (hγ' : γ < 1)
    (hj : ∀ u, 0 < u → 0 ≤ j u) (hm : AntitoneOn j (Ici 0))
    (hi : IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1))
    (hv : v ∈ Ioc (0 : ℝ) 1) (hv' : IntegrableOn j (Ioc 0 v)) :
    (∫ u in Ioc 0 v, j u) ≤ slopeMoment γ j / (1-γ) * v ^ (1-γ) :=
  integral_le_power hγ' hv.1.le hv' fun _ hu =>
    slopeMoment_pointwise hγ hj hm hi ⟨hu.1, hu.2.trans hv.2⟩

theorem secant_le_moment (hγ : 0 < γ) (hγ' : γ < 1)
    (hj : ∀ u, 0 < u → 0 ≤ j u) (hm : AntitoneOn j (Ici 0))
    (hi : IntegrableOn (fun u => γ * u ^ (γ-1) * j u) (Ioc 0 1))
    (hv : v ∈ Ioc (0 : ℝ) 1) (hv' : IntegrableOn j (Ioc 0 v)) :
    (∫ u in Ioc 0 v, j u) / v ≤ slopeMoment γ j / (1-γ) * v ^ (-γ) := by
  rw [div_le_iff₀ hv.1]
  refine (integral_le_moment hγ hγ' hj hm hi hv hv').trans_eq ?_
  rw [sub_eq_add_neg 1 γ, rpow_add hv.1, rpow_one]
  ring

end UniqueCFT.Selection.FiniteArm
end
