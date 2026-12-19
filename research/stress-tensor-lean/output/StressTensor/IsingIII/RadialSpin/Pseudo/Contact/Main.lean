module

public import StressTensor.IsingIII.RadialSpin.Pseudo.Basic
public import StressTensor.IsingIII.RadialSpin.Pseudo.Contact.Square

/-! An annular insertion preserves the two required mirror signs. Its
unaveraged sphere projection therefore tests the dual cone at energy
three, including vectors odd under the remaining mirror. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Pseudo

open MeasureTheory UniqueCFT.Radial StressTensor.Cone
open UniqueCFT.Transfer (Realization)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ t : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ} {hcf : IsConformalField μ Δ}
    {r : Realization ν p b μ} {x y : Space μ}

/-- All square-integrable annular insertions vanish at a primal-dual
contact. The exterior test vector is fixed through both projections. -/
theorem vanish (hp : Projects hμ hcf r) (ht : 0 ≤ t)
    (hx : x ∈ sectionCone hμ hcf r) (hy : Third hμ hcf y)
    (hd : Dual (sectionCone hμ hcf r) y) (ho : ⟪x,y⟫ = 0)
    (J : TemperedField → ℝ) (hj : Middle r Δ t J) (hJ : MemLp J 2 μ.toMeasure) :
    sandwich hcf.1 t x y J = 0 := by
  have he : Third hμ hcf x := hx.1
  refine vanish_of_masks ht he.2 ho ?_ hj (third_product hy hJ)
  intro W hm hw
  let z : Ambient μ := (hw.product (move hcf.1 t x.val)).toLp _
  have hz : z =ᵐ[μ.toMeasure] (fun ω => move hcf.1 t x.val ω * W ω) :=
    (hw.product _).coeFn_toLp
  have hpos : Positive r Δ z :=
    (show Positive r Δ x.val from hx.2).insert hcf.1 ht hw hm.outer hz
  have hi := product_local (inward hcf.1 ht x.property.1) hm.inner hz
  have hc := (he.1.character.inward hcf.1 t).mul hm.invariant hz
  have hw' : Positive r Δ (shell hcf.1 1 z).val := by
    rw [unit_shell]
    exact hpos.project hμ hcf hi
  have h := hd _ (hp _ (of_character hc hcf.1) hw')
  rw [component_inner, component_self _ hy.2, unit_shell,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right] at h
  refine h.trans_eq ?_
  rw [← UniqueCFT.Signed.integral_product, sandwich]
  apply integral_congr_ae
  filter_upwards [hz] with ω hω
  rw [hω, mul_assoc]

end StressTensor.IsingIII.RadialSpin.Pseudo
end
