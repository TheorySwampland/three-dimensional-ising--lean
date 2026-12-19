module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition
public import StressTensor.IsingIII.RealTime.Spectrum.Joint
public import StressTensor.IsingIII.RealTime.Continuation.Identity
public import OSReconstruction.Wightman.Reconstruction.WickRotation.OSToWightmanOSIIChapterVIHolomorphicSmearing

/-! Joint holomorphy of the spacetime integral of the mixed point
kernel. The bound on all real translates is uniform on each compact
subset of the open tube. Identity on the strictly ordered Wick section
therefore gives agreement for every positive imaginary configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped InnerProductSpace ComplexConjugate SchwartzMap
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology

variable {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν ζ μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

open QFTInfra.Foundation.Tube (forwardTube ForwardDirection)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTInfra.WightmanAxiom (approach HasBoundaryValue)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Continues orderedLabels orderedTube wickFactor)

variable {k m n : ℕ} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}

namespace Kernel

open Set
open OSReconstruction.OSIIChapterVI (differentiableOn_integral_of_compact_domination)

variable (D : Source h p ha) (M : Unit.Model μ R p)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)

theorem mixed_compact_bound {K : Set (ComplexConfig 2 n)} (hc : IsCompact K)
    (hK : K ⊆ ordered n) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ K, ∀ x : Config 2 n,
      ‖mixed D M i j e (Word.displace z x)‖ ≤ B := by
  refine hc.induction_on (p := fun L => ∃ B : ℝ, 0 < B ∧ ∀ z ∈ L, ∀ x : Config 2 n,
    ‖mixed D M i j e (Word.displace z x)‖ ≤ B)
    ⟨1,one_pos,fun _ hz => (notMem_empty _ hz).elim⟩ ?_ ?_ ?_
  · rintro _ _ hst ⟨B,hB,hb⟩
    exact ⟨B,hB,fun z hz => hb z (hst hz)⟩
  · rintro _ _ ⟨B,hB,hb⟩ ⟨C,hC,hc'⟩
    refine ⟨max B C, hB.trans_le (le_max_left _ _),fun z hz x => ?_⟩
    rcases hz with hz | hz
    · exact (hb z hz x).trans (le_max_left _ _)
    exact (hc' z hz x).trans (le_max_right _ _)
  · intro z hz
    obtain ⟨B,hB,hb⟩ := mixed_local_bound D M i j e (hK hz)
    exact ⟨_,mem_nhdsWithin_of_mem_nhds hb,B,hB,fun _ hw => hw⟩

theorem displace_continuous :
    Continuous (fun p : ComplexConfig 2 n × Config 2 n => Word.displace p.1 p.2) := by
  unfold Word.displace Tube.realPoint
  fun_prop

theorem mixed_integrable (F : Test 2 n) {z : ComplexConfig 2 n} (hz : z ∈ ordered n) :
    Integrable (fun x => F x * mixed D M i j e (Word.displace z x)) := by
  obtain ⟨B,_,hb⟩ := mixed_local_bound D M i j e hz
  have hd : Continuous (Word.displace z) :=
    displace_continuous.comp (continuous_const.prodMk continuous_id)
  have hu := (differentiable_mixed D M i j e).continuousOn.comp_continuous hd (ordered_displace hz)
  refine ((F.integrable (μ := volume)).norm.mul_const B).mono'
    (F.continuous.mul hu).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb.self_of_nhds x) (norm_nonneg _)

theorem differentiable_integral (F : Test 2 n) :
    DifferentiableOn ℂ (fun z => ∫ x, F x * mixed D M i j e (Word.displace z x)) (ordered n) := by
  let A := flattenCLEquiv n (2+1)
  let U := A.symm ⁻¹' ordered n
  let H (z : Fin (n * (2+1)) → ℂ) (x : Config 2 n) :=
    F x * mixed D M i j e (Word.displace (A.symm z) x)
  have ho : IsOpen U := (ordered_open n).preimage A.symm.continuous
  have hh := differentiable_mixed D M i j e
  have h₁ : ContinuousOn (fun q => H q.1 q.2) (U ×ˢ univ) := by
    have hc := displace_continuous.comp ((A.symm.continuous.comp continuous_fst).prodMk
      (continuous_snd (Y := Config 2 n)))
    exact (F.continuous.comp continuous_snd).continuousOn.mul
      (hh.continuousOn.comp hc.continuousOn fun q hq => ordered_displace hq.1 q.2)
  have h₂ (x : Config 2 n) : DifferentiableOn ℂ (fun z => H z x) U := by
    have hd : Differentiable ℂ (fun z => Word.displace (A.symm z) x) :=
      A.symm.differentiable.add_const (fun l => Tube.realPoint (x l))
    exact (hh.comp hd.differentiableOn (fun _ hz => ordered_displace hz x)).const_mul _
  have h₃ (K : Set (Fin (n * (2+1)) → ℂ)) (hc : IsCompact K) (hk : K ⊆ U) :
      ∃ g : Config 2 n → ℝ, Integrable g volume ∧ ∀ z ∈ K, ∀ x, ‖H z x‖ ≤ g x := by
    obtain ⟨B,_,hb⟩ := mixed_compact_bound D M i j e (hc.image A.symm.continuous)
      (image_subset_iff.mpr hk)
    refine ⟨fun x => ‖F x‖ * B, (F.integrable (μ := volume)).norm.mul_const B,?_⟩
    intro z hz x
    simp only [H,norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _ (mem_image_of_mem _ hz) x) (norm_nonneg _)
  have hD := differentiableOn_integral_of_compact_domination volume ho H h₁ h₂ h₃
  have hm : MapsTo A (ordered n) U := by
    intro z hz
    simpa only [U,mem_preimage,A.symm_apply_apply] using hz
  simpa only [Function.comp_def,H,A.symm_apply_apply] using hD.comp A.differentiable.differentiableOn hm

theorem wick_lift (Y : Config 2 n) :
    wickRotate Y = Word.lift (fun u => join 0 (foot (Y u))) (fun u => Y u 0) := by
  funext u
  exact Tube.wickPoint_split (Y u)

/-- Integral identification on the whole absolute tube, for arbitrary
joint tests. No restriction is placed on the real parts of the points. -/
theorem pairing_mixed (F : Test 2 n) {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) :
    Word.pairing (fun u => Pinch.matrix M D i j (e u)) F (Tube.after 0 z) =
      ∫ x, F x * mixed D M i j e (Word.displace z x) := by
  refine Continuation.eq_of_wick
    (Word.pairing_holomorphic_after _ Tube.closed_zero F)
    ((differentiable_integral D M i j e F).mono (fun _ => ordered_of_forward)) ?_ z hz
  intro Y hY
  have ht : StrictMono fun u => Y u 0 := fun u v huv => (hY u).2 v huv
  rw [wick_lift, Word.lift_distribution M D i j e F _ ht]
  simp_rw [Word.displace_lift]

end Kernel
end StressTensor.IsingIII.RealTime
end
