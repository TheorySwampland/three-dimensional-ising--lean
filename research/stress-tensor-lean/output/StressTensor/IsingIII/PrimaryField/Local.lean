module

public import StressTensor.IsingIII.PrimaryField.State
public import StressTensor.IsingIII.FieldIdentity.Symmetry
public import StressTensor.IsingIII.FieldIdentity.Point.Actual
public import StressTensor.IsingIII.MagneticFlow.Extension.Region

/-! Recover the whole joint-domain action from the damped vacuum
value. First use translations and injectivity of the magnetic heat
operator. Local commutativity then gives zero on a total family of
magnetic words. The adjoint identity suffices for arbitrary labels. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter Set QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D hiding box Site
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.PrimaryField
  (Index Kernel IsPrimaryKernel Reads NoHigherSpin)
open RadialSpin.Intrinsic
open scoped Topology

variable {n ℓ : ℕ} {Δ r : ℝ} {Y : Config 2 n} {c : Point 2} {K : Kernel ℓ}

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open QFTInfra.Foundation.Tube (forwardTube)
open QFTInfra.WickRotationReconstruction (wickRotate)
open RealTime.Candidate (Event place_last place_wick)
open UniqueCFT.GNS.Spectrum.Wick (timeMirror)
open FieldIdentity (VacuumMap)
open OPE.Buffered.Magnetic (vector)
open scoped InnerProductSpace

open UniqueCFT.GNS.Spectrum (timeHeat)
open WardCharge.Observable.Local (Paired)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Λ : Type*} {J : JointField 2 (GNS.space R) Λ}
    {V : JointDistribution 2 Λ} {σ : Λ} {L : Index ℓ → Λ}
    (h : IsMagneticCFTLimit ν z η R Δ) (hJ : J.IsRegular)

variable (hw : J.Represents V) (hs : JointSpectralSupport V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v)
    (ht : ∀ a : Point 2, ∃ U, J.Preserves U ∧ J.Translates U a σ ∧
      ∀ v, J.Translates U a (L v))

include hm ht in
theorem vacuum_covariant (v : Index ℓ) : (VacuumMap.ofJoint J hJ (L v)).Covariant := by
  intro a f
  obtain ⟨U,hp,hu,hl⟩ := ht a
  have he := hl v f (SchwartzMap.compSubConstCLM ℂ a f) (fun _ => rfl)
    J.vacuum J.vacuum hp.vacuum
  rw [FieldIdentity.translation_eq hm a hp hu,GNS.translationUnitary_apply] at he
  exact he.symm

include hw hs in
theorem vacuum_zero {l : Λ} (hc : (VacuumMap.ofJoint J hJ l).Covariant)
    (hz : damped hJ l = 0) {f : 𝓢(Point 2, ℂ)} (hf : HasCompactSupport ⇑f) :
    J.act l f J.vacuum = 0 := by
  let T := VacuumMap.ofJoint J hJ l
  have he : T.damped 1 = 0 := hz
  apply Subtype.ext
  apply RealTime.Band.heat_injective (RealTime.spectrum R) zero_le_one
  change (timeHeat R).T 1 (T f) = (timeHeat R).T 1 0
  rw [T.smear (VacuumMap.ofJoint_spectral hJ hw hs l) hc one_pos f hf, he]
  simp

include h hJ hm in
theorem local_zero (hσ : J.adjoint σ = σ) (hl : J.IsLocal) {l : Λ}
    {f : 𝓢(Point 2, ℂ)} (hf : HasCompactSupport ⇑f) (hv : J.act l f J.vacuum = 0) :
    J.act l f = 0 := by
  have ha : Paired (J.act (J.adjoint l) (JointField.conjugate f)) (J.act l f) :=
    fun x y => (hJ.adjoint l f x y).symm
  refine MagneticFlow.zero_of_spacelike h (show StarCore.Magnetic J σ from ⟨hσ,hm⟩)
    (C := tsupport ⇑f) hf ha.symm hv ?_
  intro g _ hg
  change J.act l f * J.act σ (JointField.complexify g) =
    J.act σ (JointField.complexify g) * J.act l f
  apply LinearMap.ext
  exact hl l σ f (JointField.complexify g) (by rw [StarCore.magnetic_tsupport]; exact hg)

include h hJ hw hs hm ht in
theorem act_zero (hσ : J.adjoint σ = σ) (hl : J.IsLocal)
    (hℓ : 3 ≤ ℓ) (hK : IsPrimaryKernel Δ ℓ K) (hr : Reads V σ L K)
    (v : Index ℓ) (f : 𝓢(Point 2, ℂ)) : J.act (L v) f = 0 := by
  have hz := damped_zero h hJ hw hs hm hσ hr hℓ hK v
  have hc := vacuum_covariant hJ hm ht v
  have he (g : 𝓢(Point 2, ℂ)) (hg : HasCompactSupport ⇑g) : J.act (L v) g = 0 :=
    local_zero h hJ hm hσ hl hg (vacuum_zero hJ hw hs hc hz hg)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have hu : (fun g => (J.act (L v) g x).val) = (fun _ => (0 : GNS.space R)) := by
    apply Continuous.ext_on SchwartzMap.dense_hasCompactSupport (hJ.continuous (L v) x)
      continuous_const
    intro g hg
    dsimp only
    rw [he g hg]
    rfl
  exact congrFun hu f

/-- Only the vacuum words of the reference scalar are needed here. -/
theorem no_higher_spin (h : IsMagneticCFTLimit ν z η R Δ)
    (Y : JointField 2 (GNS.space R) (Option (Fin 3 × Fin 3)))
    (hy : ∀ v, Y.scalarVector none v = GNS.vector R v) : NoHigherSpin Y Δ := by
  rintro ℓ hℓ Λ J σ L V hJ hl hw hs hσ hm ht ⟨K,hK,hr⟩
  exact act_zero h hJ hw hs (fun v => (hm v).trans (hy v)) ht hσ hl hℓ hK hr

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.vacuum_covariant
#check @StressTensor.IsingIII.PrimaryField.vacuum_zero
#check @StressTensor.IsingIII.PrimaryField.local_zero
#check @StressTensor.IsingIII.PrimaryField.act_zero
#check @StressTensor.IsingIII.PrimaryField.no_higher_spin

#print axioms StressTensor.IsingIII.PrimaryField.vacuum_covariant
#print axioms StressTensor.IsingIII.PrimaryField.vacuum_zero
#print axioms StressTensor.IsingIII.PrimaryField.local_zero
#print axioms StressTensor.IsingIII.PrimaryField.act_zero
#print axioms StressTensor.IsingIII.PrimaryField.no_higher_spin
