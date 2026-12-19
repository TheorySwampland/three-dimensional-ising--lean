module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Axis
public import StressTensor.IsingIII.OPE.Buffered.Observation.Transfer
public import StressTensor.IsingIII.Tilt.Change.Main

/-! Choose the time axis locally for each background configuration.
The change of labels is a finite sum, so the same choice works for
the full sphere and every second-moment law before applying compactness. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
open scoped Topology InnerProductSpace ComplexConjugate

variable {Λ : Type*} {n m : ℕ} {K : SeparatedKernel Λ} {σ : Λ}
    {τ : JointField.TensorLabel 2 Λ} {Δ C : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J₀ : JointField 2 H Label} {J : JointField 2 H Λ} {W : JointDistribution 2 Λ}

/-- Distinct background times and positive cuts suffice to prove the
uniform statement for arbitrary separated configurations. Equal times
inside the magnetic pair are allowed already in the local hypothesis. -/
theorem uniform_of_time (hY : ExtendsStress J₀ J σ τ W) (hK : IsContinuation W K)
    (ht : ∀ (n : ℕ) (l : Fin n → Λ) (x : Config 2 n) (p : Point 2),
      Function.Injective (fun i => (Fin.cons p x : Config 2 (n+1)) i 0) →
        AtPoint Δ C K σ τ l x p) :
    UniformLimit Δ C K σ τ := by
  apply uniform_of_local
  intro n l x p hx
  obtain ⟨v,hv⟩ := exists_tilt hx
  obtain ⟨m,k,c,hc⟩ := Tilt.change_axis (Δ := Δ) hY hK n l v
  obtain ⟨t,hin,hpair,hpol⟩ := (hv.and (hc.filter_mono nhdsWithin_le_nhds)).exists
  refine transfer (v := v) (t := t) (d := fun b => c b t) (k := k) hpair hpol hx ?_
  intro b
  apply ht
  rw [← Tilt.rotate_cons]
  exact hin

#check @uniform_of_time
#print axioms uniform_of_time

end StressTensor.IsingIII.OPE.Buffered.Observation
end
