module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Insertion.Reading
public import StressTensor.IsingIII.WardCharge.Observable.Local.Moment.Main
public import StressTensor.IsingIII.WardCharge.Observable.Local.WordAction.Magnetic
public import StressTensor.IsingIII.MagneticFlow.Extension.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Motion.Main
import StressTensor.IsingIII.DoubleCone.Reading.Main
import StressTensor.IsingIII.RealTime.Ward.Response
import StressTensor.IsingIII.Tilt.Reading.Main
import UniqueCFT.Conformal.Tube.Ordered

/-! Calibration of the local charge on magnetic words. First compare
ordered vacuum functions. Only after identifying their compact boundary
values do we use cyclicity to obtain equalities on the common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTInfra.WickRotationReconstruction QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (ExtendsStress IsContinuation SeparatedKernel doubleCone)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Ward
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Tube
open scoped Topology SchwartzMap InnerProductSpace

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {mesh : ℕ → ℝ} {p : NormalizationTest}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh mesh}
    {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ} {τ : JointField.TensorLabel 2 Λ}
    {V : JointDistribution 2 Λ} {K : SeparatedKernel Λ}
    (D : RealTime.Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C)
    (hY : ExtendsStress (D.joint M) Y σ τ V) (hK : IsContinuation V K) (hr : Reads V K)

include hℓ hC hT hY hK hr

/-- On the strictly ordered Euclidean chamber the magnetic response
is the differential operator on the original magnetic tube. -/
theorem magnetic_reading {n : ℕ} {u : Current.Time} {η : Current.Space}
    (hu : Current.Admissible {0} u η) (i : Fin n) (k : Fin 10)
    (x : Config 2 n) (hp : ∀ j, 0 < x j 0) (hx : StrictMono (fun j => x j 0)) :
    ⟪Y.vacuum.val, Insertion.vector hY.regular hY.represents τ (fun _ => σ)
      i u η k (wickRotate x)⟫_ℂ =
      Motion.phase k * Motion.euclidean (point (V n (fun _ => σ))) Δ i (Motion.generator k) x := by
  have hsep : Function.Injective x := fun _ _ he => hx.injective (congrFun he 0)
  have hf : ∀ᶠ X in 𝓝 x, point (V n (fun _ => σ)) (wickRotate X) =
      (T.kernel 0 n ![] X ![] : ℂ) := by
    filter_upwards [(UniqueCFT.Tube.ordered_open n).mem_nhds
      (show x ∈ QFTInfra.OsterwalderSchraderAxiom.orderedPositiveTimeRegion 2 n from
        fun j => ⟨hp j,fun _ hj => hx hj⟩)] with X hX
    exact (Tilt.strict_reading hY.spectral hK (fun _ => σ)
      (fun j => (hX j).1) (fun j j' hj => (hX j).2 j' hj)).symm.trans
        (DoubleCone.Reading.magnetic D M hℓ hT hY hK hr X (UniqueCFT.Tube.ordered_injective hX))
  rw [Insertion.vacuum_flux hY.regular hY.represents hY.spectral
    (MagneticFlow.extension_conserved D M hY) hY.locality hK hr hu _ i hp hx k]
  exact congrArg (Motion.phase k * ·) (RealTime.Ward.response h hℓ hC hT x hsep hf
    (DoubleCone.Reading.stress D M hℓ hT hY hK hr x hsep) i (Motion.generator k))

/-- The fixed charge is tested on arbitrarily long words on its two
sides. Only the marked smearing must lie under this cutoff. -/
theorem magnetic_moments (k : Fin 10) (u : Current.Time) (η : Current.Space) :
    Moment.Holds Y σ Δ k (Contract.charge Y τ k u η) u η := by
  intro n f hf i d hd hcover
  obtain ⟨θ,_,_,hn⟩ := Contract.exists_shrinking_window
  obtain ⟨v,hv,_⟩ := hn 1 one_pos
  let l : Fin n → Λ := fun _ => σ
  let L := innerSL ℂ Y.vacuum.val
  have he := Insertion.vector_edge hY.regular hY.represents hY.spectral τ l i v θ k
  obtain ⟨b,hb'⟩ := forwardConeAbs_nonempty 2 n
  have hb := (IsingI.forwardDirection_iff b).mpr hb'
  have hlim := Motion.magnetic_limit (joint_boundary hY.spectral n l)
    (he.holo L) Δ i k (magnetic_reading D M hℓ hC hT hY hK hr hv i k)
    f hf d hd b hb
  have heq := tendsto_nhds_unique (he.limit L f hf b hb) hlim
  rw [Insertion.tested_eq_variation hY.regular hY.represents
    (MagneticFlow.extension_conserved D M hY) hY.locality l i k f (hf i) hv hcover] at heq
  refine heq.trans ?_
  rw [← Insertion.vacuum_distribution hY.regular hY.represents]
  unfold realTensor
  rw [distribution_word hY.regular hY.represents _ _ _ (SchwartzMap.productTensor_apply _),
    JointField.wordVector,JointField.scalarVector,List.map_ofFn]
  rfl

/-- The geometric group is fixed in advance. The local expression of
its derivative uses the actual stress of this extension. -/
theorem magnetic_action {k : Fin 10} {U : OneParameterUnitaryGroup (GNS.space R)}
    (hU : MagneticFlow.Acts R Δ k U) {O : Set (Point 2)} {u : Current.Time} {η : Current.Space}
    (hu : Current.Admissible O u η) :
    MagneticAction Y σ O U (Contract.charge Y τ k u η) := by
  have hm := MagneticFlow.extension_magnetic D M hY
  have hq := Contract.charge_paired hY.regular hY.tensor k u η
  refine magneticAction_of_letter hm hU _ ?_
  intro f hf d hd
  exact Moment.letter h hY.regular hm hq (magnetic_moments D M hℓ hC hT hY hK hr k u η)
    f hf.1 d hd (Contract.admissible_mono hf.2 hu)

end StressTensor.IsingIII.WardCharge.Observable.Local
end
