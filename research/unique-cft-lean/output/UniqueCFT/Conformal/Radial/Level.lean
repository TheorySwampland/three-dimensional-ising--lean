module

public import UniqueCFT.Conformal.Radial.PrimaryPair
public import UniqueCFT.Analysis.CompactBound.Resolvent
import Mathlib.Tactic.Linarith

/-! Each nonzero level of the transfer is finite-dimensional. Its
orthogonal projection and its label agree for every choice of positive
radial time, even for labels outside the physical spectrum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open Module.End CompactBound
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ) {w : Space μ}

def level (d : ℝ) : Submodule ℝ (Space μ) :=
  eigenspace (S hs 1).toLinearMap (exp (-d))

def component (d : ℝ) : Space μ →L[ℝ] Space μ := proj (S hs 1) d

theorem component_bound (d : ℝ) : ‖component hs d‖ ≤ 1 := proj_norm _ _

theorem component_inner (d : ℝ) (x y : Space μ) :
    ⟪component hs d x,y⟫ = ⟪x,component hs d y⟫ := proj_inner _ _ _ _

theorem component_self (hw : Mode hs d w) : component hs d w = w :=
  proj_self (by simpa using hw 1 zero_le_one)

include hμ in
theorem finite_level (d : ℝ) : FiniteDimensional ℝ (level hs d) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (S_compact hμ hs one_pos) _ (exp_pos _).ne'

include hμ in
theorem mem_level_iff : w ∈ level hcf.1 d ↔ Mode hcf.1 d w := by
  rw [level,mem_eigenspace_iff]
  exact ⟨mode_of_one hμ hcf,fun h => by simpa using h 1 zero_le_one⟩

include hμ in
theorem component_mode (d : ℝ) (x : Space μ) : Mode hcf.1 d (component hcf.1 d x) :=
  mode_of_one hμ hcf (proj_eigen (S hcf.1 1) d x)

include hμ in
theorem component_other (hw : Mode hcf.1 e w) (hne : d ≠ e) : component hcf.1 d w = 0 :=
  proj_other (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (by simpa using hw 1 zero_le_one) hne

include hμ in
theorem component_scale (d : ℝ) (ht : 0 ≤ t) (x : Space μ) :
    component hcf.1 d (S hcf.1 t x) = exp (-t*d) • component hcf.1 d x := by
  apply ext_inner_right ℝ
  intro y
  rw [component_inner,S_symmetric hμ hcf t x,component_mode hμ hcf d y t ht]
  refine (real_inner_smul_right x (component hcf.1 d y) (exp (-t*d))).trans ?_
  rw [← component_inner]
  exact (real_inner_smul_left (component hcf.1 d x) y (exp (-t*d))).symm

include hμ in
theorem component_time (d : ℝ) (ht : 0 < t) :
    proj (S hcf.1 t) (t*d) = component hcf.1 d := by
  apply mode_ext hμ hcf
  intro e x hx
  have he : S hcf.1 t x = exp (-(t*e)) • x := by rw [hx t ht.le,neg_mul]
  by_cases h : d = e
  · rw [h,proj_self he,component_self hcf.1 hx]
  · rw [proj_other (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (S_selfAdjoint hμ hcf t)) he (mul_right_injective₀ ht.ne' |>.ne h),
      component_other hμ hcf hx h]

include hμ in
theorem reduced_inverse (d : ℝ) (ht : 0 < t) :
    ∃ G : Space μ →L[ℝ] Space μ,
      (∀ x, G (S hcf.1 t x - exp (-t*d) • x) = x - component hcf.1 d x) ∧
      (∀ x, S hcf.1 t (G x) - exp (-t*d) • G x = x - component hcf.1 d x) ∧
      (∀ x, component hcf.1 d (G x) = 0) ∧ ∀ x, G (component hcf.1 d x) = 0 := by
  obtain ⟨G,hG⟩ := reduced (S_compact hμ hcf.1 ht)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf t)) (t*d)
  rw [← component_time hμ hcf d ht,neg_mul]
  exact ⟨G,hG.left,hG.right,hG.erase,hG.erase'⟩

end UniqueCFT.Radial
end
