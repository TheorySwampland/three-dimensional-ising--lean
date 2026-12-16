module

public import UniqueCFT.Conformal.Radial.TurnPeriod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! First recover reflections whose normals belong to a coordinate
plane. Any remaining normal can be obtained from one of these by a
second reflection supported in another coordinate plane. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Real QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} {hμ : IsSubsequentialScalingLimit ν p m μ}
    {hs : IsScaleCovariant μ Δ} {u : Space μ} {i j : Fin 3}

theorem reflect_planeNormal {a : ℝ} (ha : cos a ≠ 0) (u : Space μ) :
    reflect hμ (planeNormal i j a) u = reflect hμ (axis j - tan a • axis i) u := by
  have ht : planeNormal i j a = cos a • (axis j - tan a • axis i) := by
    rw [planeNormal,smul_sub,smul_smul,Real.tan_eq_sin_div_cos,mul_div_cancel₀ _ ha]
  rw [ht,reflect_normal_smul hμ _ ha]

theorem CubicInvariant.fixed_plane (h : CubicInvariant hμ u) (hu : Primary hμ hs d u)
    (hij : i ≠ j) (hb : TurnBound hμ hs d i j) (a b : ℝ) :
    reflect hμ (a • Radial.axis i + b • Radial.axis j) u = u := by
  by_cases hz : b = 0
  · rw [hz,zero_smul,add_zero]
    by_cases ha : a = 0
    · simp [ha]
    rw [reflect_normal_smul hμ _ ha,h.axis]
  have hq := hb.fixed hij hu (h.quarter hij) (arctan (-a/b))
  rw [turn_apply,h.axis,reflect_planeNormal (cos_arctan_pos _).ne',tan_arctan] at hq
  have ht : a • Radial.axis i + b • Radial.axis j =
      b • (Radial.axis j - (-a/b) • Radial.axis i) := by
    rw [smul_sub,smul_smul,mul_div_cancel₀ _ hz,neg_smul,sub_neg_eq_add,add_comm]
  rw [ht,reflect_normal_smul hμ _ hz,hq]

private theorem plane_resolution (y : Point 2) :
    ∃ c : ℝ, sqLength (y 0 • axis 0 + c • axis 1) = sqLength y ∧
      y 0 • axis 0 + c • axis 1 - y = (c - y 1) • axis 1 + (-y 2) • axis 2 := by
  let c := √((y 1)^2+(y 2)^2)
  have hc : c^2 = (y 1)^2+(y 2)^2 := Real.sq_sqrt (by positivity)
  refine ⟨c,?_,?_⟩
  · norm_num [sqLength,dotProduct,Fin.sum_univ_succ,axis,Pi.single_apply]
    linarith only [hc]
  · funext k
    fin_cases k <;> norm_num [axis,Pi.single_apply]

theorem CubicInvariant.scalar_of_turn (h : CubicInvariant hμ u) (hu : Primary hμ hs d u)
    (h₁ : TurnBound hμ hs d 0 1) (h₂ : TurnBound hμ hs d 1 2) : Scalar hμ u := by
  intro y
  obtain ⟨c,hc,he⟩ := plane_resolution y
  let z := y 0 • Radial.axis 0 + c • Radial.axis 1
  have hz : reflect hμ z u = u := h.fixed_plane hu (by decide : (0:Fin 3) ≠ 1) h₁ _ _
  have hd : reflect hμ (z-y) u = u := by
    unfold z
    rw [he]
    exact h.fixed_plane hu (by decide : (1:Fin 3) ≠ 2) h₂ _ _
  have ht := reflect_conjugate hμ (z-y) z u
  rw [hd,hz,hd,mirror_compare hc] at ht
  exact ht.symm

end UniqueCFT.Radial
end
