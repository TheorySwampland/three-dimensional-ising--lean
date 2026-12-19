module

public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Basic

/-! A sphere vector is local on both sides of its sphere. Pulling the
projection back to the ambient law therefore lets each slot of the
slope be tested against the complement of its own region. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : FieldLaw} {Δ r : ℝ} (hs : IsScaleCovariant μ Δ)

theorem shell_local_inside (hr : 0 < r) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside r)ᶜ, ⟪Y, X⟫ = 0) :
    shell hs r X = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [shell_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    move_inner, real_inner_comm, inner_zero_left]
  have hv := move_outside hs (below_outside μ v.property) (-Real.log r)
  rw [neg_neg, Real.exp_log hr, mul_one] at hv
  exact hX _ (localSpace_mono μ (show outside r ⊆ (inside r)ᶜ from
    fun _ h h' => lt_asymm (α := ℝ) h h') hv)

theorem shell_local_outside (hr : 0 < r) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (outside r)ᶜ, ⟪Y, X⟫ = 0) :
    shell hs r X = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [shell_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    move_inner, real_inner_comm, inner_zero_left]
  have hv := move_inside hs (below_inside μ v.property) (-Real.log r)
  rw [neg_neg, Real.exp_log hr, mul_one] at hv
  exact hX _ (localSpace_mono μ (show inside r ⊆ (outside r)ᶜ from
    fun _ h h' => lt_asymm (α := ℝ) h h') hv)

theorem slope_local_left (b : ℝ) (G X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside (Real.exp (-b)))ᶜ, ⟪Y, X⟫ = 0) :
    slope hs b X G = 0 := by
  rw [slope, shell_local_inside hs (Real.exp_pos _) X hX, map_zero, inner_zero_left, neg_zero]

theorem slope_local_right (b : ℝ) (F X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (outside 1)ᶜ, ⟪Y, X⟫ = 0) :
    slope hs b F X = 0 := by
  rw [slope, shell_local_outside hs one_pos X hX, inner_zero_right, neg_zero]

end StressTensor.IsingIII.RadialSpin.Odd
end
