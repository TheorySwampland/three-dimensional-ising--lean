module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Moment.Word
public import StressTensor.IsingIII.MagneticFlow.Extension.Sum

/-! Lift a one-slot magnetic Ward identity from vacuum moments to the
whole invariant domain of the given joint field. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Moment

open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ}
    {σ : Λ} {k : Fin 10} {Q : Module.End ℂ Y.domain}
    {h₀ : Current.Time} {η₀ : Current.Space}

/-- Move a reversed prefix across the pairing to test the output against
every compact magnetic word. Totality gives equality on compact input
words, and adjointness then gives equality on the full common domain. -/
theorem letter (h : IsMagneticCFTLimit ν z μ R Δ) (hY : Y.IsRegular)
    (hm : StarCore.Magnetic Y σ) (hq : Paired Q Q) (hM : Holds Y σ Δ k Q h₀ η₀)
    (f : RealTest) (hf : HasCompactSupport ⇑f) (d : RealTest)
    (hd : ∀ x, d x = (Δ - 3) * Ward.weight k x * f x - fderiv ℝ f x (Ward.velocity k x))
    (hw : Current.Admissible (tsupport ⇑f) h₀ η₀) :
    variation Q (Y.act σ (JointField.complexify f)) = Y.act σ (JointField.complexify d) := by
  refine MagneticFlow.eq_of_local_words h hm isOpen_univ Set.univ_nonempty
    (variation_paired hq (MagneticFlow.act_pair hY _ _)) (MagneticFlow.act_pair hY _ _) ?_
  intro v hv
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (Wick.actualPair h.2.1.reconstruction).zero_of_local_orthogonal isOpen_univ Set.univ_nonempty
  intro u hu
  apply inner_eq_zero_symm.mp
  rw [inner_sub_right, sub_eq_zero, ← hm.2 u]
  have he := hM.vacuum f hf d hd hw u.reverse v
    (fun g hg => (hu g (List.mem_reverse.mp hg)).1) (fun g hg => (hv g hg).1)
  have hp := (magnetic_paired hY hm.1 u).symm
  rw [hp, hp] at he
  exact he

#check @letter
#print axioms letter

end StressTensor.IsingIII.WardCharge.Observable.Local.Moment
end
