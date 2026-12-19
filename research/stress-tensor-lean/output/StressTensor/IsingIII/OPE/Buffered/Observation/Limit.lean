module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Bound
public import StressTensor.IsingIII.OPE.Buffered.Observation.Reading
public import StressTensor.IsingIII.OPE.Buffered.Observation.Rotation
import Mathlib.Tactic.Linarith

/-! For every joint extension of the marked physical fields, the same
analytic continuation works for every background, full separation,
unit direction and angular law. Local bounds use only the two sides of
the chosen cuts. -/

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

open UniqueCFT UniqueCFT.GNS.Spectrum QFTModel.Ising3D
open UniqueCFT.Diamond.Domain.Magnetic.Plane (foot)

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {mesh : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p₀ : NormalizationTest} {ha : IsVanishingMesh mesh}
    (D : RealTime.Source h p₀ ha) (M : RealTime.Unit.Model μ R p₀)
    {J : JointField 2 (GNS.space R) Λ} {W : JointDistribution 2 Λ}
    (hY : ExtendsStress (D.joint M) J σ τ W) (hK : IsContinuation W K) (hread : Tube.Reads W K)
    {k : ℕ}

variable {ℓ : ℝ × ℝ} {T : StressInsertion}

include hY hK hread in
/-- In a time chart with a strictly separated middle point, the two
exterior vectors are locally bounded independently of the direction. -/
theorem local_limit (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (l : Fin n → Λ) (x : Config 2 n) (p : Point 2)
    (hx : Function.Injective (fun i => (Fin.cons p x : Config 2 (n+1)) i 0)) :
    AtPoint Δ C K σ τ l x p := by
  have hi : Function.Injective (Fin.cons p x : Config 2 (n+1)) :=
    fun _ _ he => hx (congrFun he 0)
  obtain ⟨k,m,a,d,B,hd,hB,hq⟩ := bounded_layout hY.regular hY.represents l hx
  intro ε hε
  have hb := bounded_readings (Λ := Λ) (n := n) D M hℓ hT hd B hB hε
  have hr : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ 2*r < d := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hd))]
      with r hr hrd
    exact ⟨hr,by linarith only [show r < d/2 from hrd]⟩
  filter_upwards [eventually_separated hi, eventually_continuous_pair hK Δ σ l hi,
    tendsto_fst.eventually hq, tendsto_snd.eventually (hr.and hb)] with q hsep hc hside hrq
  obtain ⟨hL,hR,hξ,hη⟩ := hside
  obtain ⟨⟨hpos,hsmall⟩,hbound⟩ := hrq
  refine hbound K σ τ l q.1.2 q.1.1 _ _ hξ hη ?_ ?_
  · exact pair_reading D M hY hK hread a l hL hR hpos hsmall hsep.2 hc
  exact fun e _ => stress_reading D M hY hK hread a l hL hR hd hsep.1 e

include hY hK hread in
theorem uniform_limit (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) :
    UniformLimit Δ C K σ τ :=
  uniform_of_time hY hK (fun _ => local_limit D M hY hK hread hℓ hT)

/-- The magnetic representation and tensor are fixed before extending
the list of fields. Each extension has one kernel for all its tests. -/
theorem for_every_background (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) :
    ForEveryBackground (D.joint M) Δ C := by
  intro Λ Y σ τ V hY
  obtain ⟨K,hK,hread⟩ := Tube.extension_continuation hY
  exact ⟨K,hK,uniform_limit D M hY hK hread hℓ hT⟩

#check @local_limit
#print axioms local_limit
#check @uniform_limit
#print axioms uniform_limit
#check @for_every_background
#print axioms for_every_background

end StressTensor.IsingIII.OPE.Buffered.Observation
end
