module

public import UniqueCFT.Entropy.Loop.Fillet.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The ratio between the two normal velocities is the tangent of
the half-angle, divided by the sum of the radii. This also controls
the weighted integrals at the zero-angle end. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

variable {s u β φ : ℝ} {F j : ℝ → ℝ}

theorem half_weight (hφ : φ ∈ Icc 0 (1/2:ℝ)) :
    1-cos φ = tan (φ/2) * sin φ := by
  rcases hφ.1.eq_or_lt with he|he
  · simp [← he]
  rw [cos_half_ratio ⟨he,hφ.2⟩,sin_eq_two_mul_tan_half_div_one_add_tan_half_sq]
  field_simp
  ring

theorem half_mem (hφ : φ ∈ Icc 0 (1/2:ℝ)) :
    φ/2 ∈ Ioo (-(π/2)) (π/2) :=
  ⟨by linarith only [hφ.1,pi_pos],by linarith only [hφ.2,two_le_pi]⟩

theorem rise_weight_integrable (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hj : IntegrableOn j (Ioi 0)) :
    IntegrableOn (fun φ => s*((1-cos φ)*j (rise s φ))) (Ioc 0 β) := by
  have ht := (rise_integral hs hb j).1.mp (hj.mono_set Ioc_subset_Ioi_self)
  have hc : ContinuousOn (fun φ => tan (φ/2)) (Icc 0 β) :=
    Real.continuousOn_tan_Ioo.comp (continuous_id.div_const 2).continuousOn
      (fun _ h => half_mem ⟨h.1,h.2.trans hb.2⟩)
  refine (ht.mul_continuousOn_of_subset hc measurableSet_Ioc isCompact_Icc
    Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
  intro φ hφ
  dsimp only
  rw [half_weight ⟨hφ.1.le,hφ.2.trans hb.2⟩]
  ring

theorem integrate_pieces (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 (1/2:ℝ))
    {P Q : ℝ → ℝ} (hp : IntegrableOn P (Ioc 0 β)) (hq : IntegrableOn Q (Ioi (rise s β)))
    (h₁ : ∀ φ ∈ Ioc 0 β, s*cos (β-φ) * F (arcX s u β φ) = P φ)
    (h₂ : ∀ y ∈ Ioi (rise s β), (sin β)⁻¹ * F (tailX s u β y) = Q y)
    (h₃ : ∀ x, -(u*sin β) ≤ x → F x = 0) :
    IntegrableOn F (Iio 0) ∧
    (∫ x in Iio 0, F x) = (∫ φ in Ioc 0 β, P φ) + ∫ y in Ioi (rise s β), Q y := by
  let a := -(s+u)*sin β
  let b := -(u*sin β)
  have hab : a ≤ b := by unfold a b; linarith only [mul_pos hs (axis_angle_sin hb)]
  have hb₀ : b ≤ 0 := neg_nonpos.mpr (mul_pos hu (axis_angle_sin hb)).le
  obtain ⟨hI,hA⟩ := arc_integral hs hb F P h₁
  obtain ⟨hJ,hB⟩ := tail_integral hb F Q h₂
  have ht : IntegrableOn F (Iio a) := hJ.mpr hq
  have ha : IntegrableOn F (Ico a b) := hI.mpr hp
  have hz : EqOn F (fun _ => 0) (Ico b 0) := fun x hx => h₃ x hx.1
  have hi : IntegrableOn F (Ico b 0) :=
    (integrableOn_congr_fun hz measurableSet_Ico).mpr (by simp)
  have sep (x y : ℝ) : Disjoint (Iio x) (Ico x y) :=
    Set.disjoint_left.mpr fun _ h k => (not_lt.mpr k.1) h
  rw [← Iio_union_Ico_eq_Iio hb₀,← Iio_union_Ico_eq_Iio hab]
  have h₀ := ht.union ha
  have hh : Disjoint (Iio a ∪ Ico a b) (Ico b 0) := by
    rw [Iio_union_Ico_eq_Iio hab]
    exact sep _ _
  refine ⟨h₀.union hi,?_⟩
  rw [setIntegral_union hh measurableSet_Ico h₀ hi,
    setIntegral_union (sep a b) measurableSet_Ico ht ha,setIntegral_congr_fun measurableSet_Ico hz,
    integral_zero,add_zero,hA,hB,add_comm]

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
