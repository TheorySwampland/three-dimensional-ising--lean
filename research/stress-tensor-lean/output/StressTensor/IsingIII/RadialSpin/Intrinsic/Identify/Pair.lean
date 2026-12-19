module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Complex.Basic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Separated

/-! A common real tensor for both parts of a complex array gives a single
complex coefficient. Its value is determined by one nonzero entry. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open UniqueCFT.Radial QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped InnerProductSpace

variable {μ : FieldLaw} {W : Tensor →ₗ[ℝ] Space μ}
    {w : Fin 3 → Fin 3 → Sphere μ}

theorem complex_of_parts (hne : W (Matrix.single 0 1 1) ≠ 0) {a b : ℝ}
    (hr : ∀ i j, re (w i j) = a • W (Matrix.single i j 1))
    (hi : ∀ i j, im (w i j) = b • W (Matrix.single i j 1)) :
    ∃! c : ℂ, ∀ i j, w i j = c • embed (W (Matrix.single i j 1)) := by
  let c : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have he (i j) : w i j = c • embed (W (Matrix.single i j 1)) := by
    refine (parts (w i j)).symm.trans ?_
    unfold c
    rw [hr, hi, map_smul, map_smul, add_smul, mul_smul,
      Complex.coe_smul, Complex.coe_smul]
    rfl
  have hv : embed (W (Matrix.single 0 1 1)) ≠ 0 := by
    intro hz
    exact hne (embed.injective (hz.trans (map_zero embed).symm))
  exact ⟨c, he, fun d hd => smul_left_injective ℂ hv ((hd 0 1).symm.trans (he 0 1))⟩

/-- The coefficient is unchanged in pairings with arbitrary real probes.
The complex vector occupies the linear slot of the inner product. -/
theorem complex_pairing {c : ℂ}
    (hw : ∀ i j, w i j = c • embed (W (Matrix.single i j 1)))
    (i j : Fin 3) (y : Space μ) :
    ⟪embed y, w i j⟫_ℂ = c * (⟪y, W (Matrix.single i j 1)⟫_ℝ : ℂ) := by
  rw [hw]
  exact (inner_smul_right (embed y) (embed (W (Matrix.single i j 1))) c).trans
    (congrArg (c * ·) (embed_inner y (W (Matrix.single i j 1))))

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
