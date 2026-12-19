module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Assembly.Polarization
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Turn.Main

/-! The scalar identities against a separating family determine a
conserved tensor. The small rotation interval may depend on the test. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)

theorem conserved_of_entries {ι : Type*} (V : ι → Space μ)
    (hV : ∀ x : Space μ, (∀ z, ⟪V z, x⟫ = 0) → x = 0)
    (U : Fin 3 → Fin 3 → Space μ) (hm : ∀ i j, Mode hcf.1 3 (U i j))
    (hs : ∀ z i j, ⟪V z, U i j⟫ = ⟪V z, U j i⟫)
    (ht : ∀ z, (∑ i, ⟪V z, U i i⟫) = 0)
    (hr : ∀ z (i j : Fin 3), i < j → ∀ᶠ t in 𝓝 (0 : ℝ), ∀ k l,
      ⟪V z, U k l⟫ = ∑ r, ∑ s,
        (Primary.Frame.rotation i j t r k * Primary.Frame.rotation i j t s l) *
          ⟪turn hμ i j t (V z), U r s⟫)
    (hd : ∀ z j, (∑ i, ⟪V z, descendant hμ hcf.1 3 (axis i) (U i j)⟫) = 0) :
    ConservedTensor hμ hcf.1 (assemble U) := by
  have hsym (i j : Fin 3) : U i j = U j i := by
    apply sub_eq_zero.mp
    apply hV
    intro z
    rw [inner_sub_right, hs z i j, sub_self]
  have hmode := assemble_mode U hm
  refine ⟨⟨assemble_symmetric U hsym, ?_, rotation_of_local hμ hcf V hV hmode ?_⟩, hmode, ?_⟩
  · rw [assemble_one]
    apply hV
    intro z
    rw [inner_sum, ht]
  · intro z i j hij
    filter_upwards [hr z i j hij] with t he
    exact assemble_rotate_pair U (V z) (turn hμ i j t (V z)) (Primary.Frame.rotation i j t) he
  · intro j
    apply hV
    intro z
    simp only [assemble_single, inner_sum]
    exact hd z j

end StressTensor.IsingIII.RadialSpin.Intrinsic
