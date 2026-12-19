module

public import StressTensor.IsingIII.WardCharge.Observable.Local.WordAction.Group
public import StressTensor.IsingIII.WardCharge.Observable.Local.WordAction.Main

/-! A commutator identity on each real magnetic smearing determines
the generator on every magnetic word supported in the same region.
The same joint representation is used for the whole product. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Minkowski (openFutureCone)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ : ℝ}
    {R : WightmanFamily 2} {Λ : Type*} {n : ℕ}
    {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {k : Fin 10} {U : OneParameterUnitaryGroup (GNS.space R)} {O : Set (Point 2)}

/-- The group supplies the differentiated tests. Only the undifferentiated
letters have to be localized for the charge identity. -/
theorem magneticAction_of_letter (hm : StarCore.Magnetic Y σ)
    (hu : MagneticFlow.Acts R Δ k U) (Q : Module.End ℂ Y.domain)
    (ha : ∀ f : RealTest, Edge.Supported O f → ∀ d : RealTest,
      (∀ x, d x = (Δ - 3) * Ward.weight k x * f x - fderiv ℝ f x (Ward.velocity k x)) →
      variation Q (Y.act σ (JointField.complexify f)) = Y.act σ (JointField.complexify d)) :
    MagneticAction Y σ O U Q := by
  intro u hs
  have hf (i : Fin u.length) : Edge.Supported O (u.get i) := hs _ (List.get_mem u i)
  obtain ⟨d,hd,hder⟩ := hu.2.1 u.length u.get (fun i => (hf i).1)
  rw [List.ofFn_get] at hder
  refine hder.congr_deriv ?_
  let A := fun f : RealTest => Y.act σ (JointField.complexify f)
  have hw (f : Fin u.length → RealTest) :
      Y.word (StarCore.magneticWord σ (List.ofFn f)) = (List.ofFn (A ∘ f)).prod := by
    simp only [StarCore.magneticWord, JointField.word, List.map_ofFn]
    rfl
  have he := hw u.get
  rw [List.ofFn_get] at he
  rw [he, variation_prod, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : variation Q ((A ∘ u.get) i) = A (d i) := ha _ (hf i) _ (hd i)
  rw [hi, ← Function.comp_update, ← hm.2, JointField.vector, hw]

end StressTensor.IsingIII.WardCharge.Observable.Local
end
