module

public import StressTensor.Unitarity.Finite.Direction
public import StressTensor.Unitarity.Finite
public import StressTensor.Unitarity.Gram.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! Orthogonal splitting into primaries and first descendants at arbitrary
radial energies. No spectral information past compactness is assumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter QFTInfra.Foundation UniqueCFT.Radial Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {x : Space μ}

include hμ in
theorem mode_zero_of_negative (hx : Mode hcf.1 d x) (hd : d < 0) : x = 0 := by
  by_contra hn
  have h := (eigen_bounds hμ hcf hn (hx 1 zero_le_one)).2
  exact hd.not_ge (by linarith only [Real.exp_le_one_iff.mp h])

theorem vector_decomposition (v : Point 2) :
    v = v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 := by
  ext i
  fin_cases i <;> simp [axis]

theorem descendant_nonpositive (hx : Mode hcf.1 d x) (hd : d ≤ 0) (v : Point 2) :
    descendant hμ hcf.1 d v x = 0 := by
  have hp : Primary hμ hcf.1 d x := by
    refine ⟨hx, ?_⟩
    intro w hw y
    rw [mode_zero_of_negative hμ hcf hw (by linarith), descendant]
    simp [fieldAt]
  have he (i : Fin 3) : descendant hμ hcf.1 d (axis i) x = 0 := by
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [diagonal hμ hcf hp]
    by_cases h : d = 0
    · simp [h]
    rw [mode_zero_of_negative hμ hcf hx (hd.lt_of_ne h), norm_zero]
    ring
  rw [vector_decomposition v, descendant_add_direction hμ hcf hx,
    descendant_direction hμ hcf hx, descendant_smul_direction hμ hcf hx]
  simp only [he, smul_zero, add_zero]

/-- Restriction of each fixed directional descendant to one level is
linear, hence continuous by finite dimensionality. -/
def lineDerivative (d : ℝ) (v : Point 2) : level hcf.1 d →ₗ[ℝ] Space μ where
  toFun w := descendant hμ hcf.1 d v w.val
  map_add' x y := by
    refine HasDerivAt.deriv ?_
    have hx := fieldAt_line_deriv hμ hcf ((mem_level_iff hμ hcf).mp x.property) v
    have hy := fieldAt_line_deriv hμ hcf ((mem_level_iff hμ hcf).mp y.property) v
    exact (hx.fun_add hy).congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp only [Submodule.coe_add, fieldAt_add])
  map_smul' c x := by
    refine HasDerivAt.deriv ?_
    have hx := fieldAt_line_deriv hμ hcf ((mem_level_iff hμ hcf).mp x.property) v
    refine (hx.const_smul c).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, fieldAt, map_smul]
    rw [smul_comm]

theorem lift_derivative (d : ℝ) (v : Point 2) (F : Space μ →L[ℝ] ℝ) :
    ∃ G : Space μ →L[ℝ] ℝ, ∀ w : Space μ, Mode hcf.1 d w →
      G w = F (descendant hμ hcf.1 d v w) := by
  have := finite_level hμ hcf.1 d
  let W := level hcf.1 d
  refine ⟨F.comp ((lineDerivative hμ hcf d v).toContinuousLinearMap.comp
    W.orthogonalProjectionOnto), fun w hw => ?_⟩
  have he : (W.orthogonalProjectionOnto w).val = w :=
    Submodule.starProjection_eq_self_iff.mpr ((mem_level_iff hμ hcf).mpr hw)
  change F (descendant hμ hcf.1 d v (W.orthogonalProjectionOnto w).val) = _
  rw [he]

/-- It suffices to prove a submodule property on all primaries and
on individual descendants, without choosing bases of either space. -/
theorem mode_induction (W : Submodule ℝ (Space μ)) (hx : Mode hcf.1 d x)
    (hp : ∀ y, Primary hμ hcf.1 d y → y ∈ W)
    (hd : ∀ w, Mode hcf.1 (d - 1) w → ∀ v, descendant hμ hcf.1 (d - 1) v w ∈ W) :
    x ∈ W := by
  let T : Set (Space μ) := {z | ∃ w, Mode hcf.1 (d - 1) w ∧
    ∃ v, z = descendant hμ hcf.1 (d - 1) v w}
  let V := Submodule.span ℝ T
  have hV : V ≤ level hcf.1 d := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, v, rfl⟩
    apply (mem_level_iff hμ hcf).mpr
    simpa only [sub_add_cancel] using descendant_mode hμ hcf hw v
  have hW : V ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, v, rfl⟩
    exact hd w hw v
  have := finite_level hμ hcf.1 d
  have : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV
  let z := V.starProjection x
  have hz : z ∈ V := V.starProjection_apply_mem x
  have hu : Primary hμ hcf.1 d (x - z) := by
    refine ⟨(mem_level_iff hμ hcf).mp ((level hcf.1 d).sub_mem
      ((mem_level_iff hμ hcf).mpr hx) (hV hz)), ?_⟩
    intro w hw v
    exact (Submodule.mem_orthogonal' V _).mp (Submodule.sub_starProjection_mem_orthogonal x) _
      (Submodule.subset_span ⟨w, hw, v, rfl⟩)
  exact (sub_add_cancel x z) ▸ W.add_mem (hp _ hu) (hW hz)

end StressTensor.Separation
end
