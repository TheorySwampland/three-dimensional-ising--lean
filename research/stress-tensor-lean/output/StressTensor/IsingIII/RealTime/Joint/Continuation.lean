module

public import StressTensor.IsingIII.RealTime.Joint.Analytic

/-! The mixed kernel has the physical joint distribution as boundary
along every forward direction. In fact the translated joint tests may
move at the same time as the complex configurations. The same kernel
at strictly ordered Wick times recovers the prescribed insertion. -/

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

variable (D : Source h p ha) (M : Unit.Model μ R p)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)

theorem ordered_letter (u : Fin n) :
    D.letter M (orderedLabels i j e u) = Pinch.matrix M D i j (e u) := by
  unfold orderedLabels
  cases e u <;> rfl

theorem ordered_wightman :
    D.wightman M n (orderedLabels i j e) =
      Word.realDistribution (fun u => Pinch.matrix M D i j (e u)) :=
  congrArg Word.realDistribution (funext (ordered_letter D M i j e))

theorem mixed_tendsto {ι : Type*} {l : Filter ι}
    {F : Test 2 n} {g : ι → Test 2 n} {b : Config 2 n} {v : ι → ComplexConfig 2 n}
    (hg : Tendsto g l (𝓝 F))
    (hv : Tendsto v l (𝓝[forwardTube 2 n] (fun u => Tube.realPoint (b u)))) :
    Tendsto (fun r => ∫ x, mixed D M i j e (Word.displace (v r) x) * g r x) l
      (𝓝 (D.wightman M n (orderedLabels i j e) (F.compSubConstCLM ℂ b))) := by
  let P := fun u => Pinch.matrix M D i j (e u)
  have h := Word.pairing_boundary_after P Tube.closed_zero b hg hv
  rw [Word.distribution_real_after P b (fun u => Word.slot_spatial M D i j (e u))
    Tube.closed_zero] at h
  rw [ordered_wightman]
  refine h.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hv).2] with r hr
  refine (pairing_mixed D M i j e (g r) hr).trans ?_
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

theorem approach_displace (η x : Config 2 n) (ε : ℝ) :
    Word.displace (approach 0 η ε) x = approach x η ε := by
  funext u r
  simp only [Word.displace, approach, Pi.zero_apply, Complex.ofReal_zero, zero_add,
    Pi.add_apply, Tube.realPoint]
  exact add_comm _ _

theorem approach_tendsto {η : Config 2 n} (hη : ForwardDirection η) :
    Tendsto (fun ε : ℝ => approach 0 η ε) (𝓝[>] 0)
      (𝓝[forwardTube 2 n] (fun u => Tube.realPoint ((0 : Config 2 n) u))) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun ε : ℝ => approach 0 η ε) := by
      unfold approach
      fun_prop
    have he : approach 0 η 0 = fun u => Tube.realPoint ((0 : Config 2 n) u) := by
      funext u r
      simp [approach, Tube.realPoint]
    rw [← he]
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact IsingI.approach_mem_forwardTube hη hε _

theorem mixed_hasBoundaryValue :
    HasBoundaryValue (mixed D M i j e) (D.wightman M n (orderedLabels i j e)) := by
  intro F η hη
  have ht := mixed_tendsto D M i j e (F := F) (b := 0) tendsto_const_nhds (approach_tendsto hη)
  have he : F.compSubConstCLM ℂ 0 = F := by
    ext x
    rw [SchwartzMap.compSubConstCLM_apply, sub_zero]
  simpa only [approach_displace, he] using ht

theorem mixed_boundary :
    UniqueCFT.Tube.Boundary (mixed D M i j e) (D.wightman M n (orderedLabels i j e)) :=
  ⟨mixed_forward D M i j e, fun F _ => mixed_hasBoundaryValue D M i j e F⟩

theorem mixed_growth {K : Set (Config 2 n)} (hc : IsCompact K)
    (hK : K ⊆ {η | ForwardDirection η}) :
    ∃ B : ℝ, 0 < B ∧ ∀ x η : Config 2 n, η ∈ K → ‖mixed D M i j e (approach x η 1)‖ ≤ B := by
  have hv : Continuous (fun η : Config 2 n => approach 0 η 1) := by unfold approach; fun_prop
  have hs : (fun η : Config 2 n => approach 0 η 1) '' K ⊆ ordered n := by
    rintro _ ⟨η,hη,rfl⟩
    exact ordered_of_forward (IsingI.approach_mem_forwardTube (hK hη) one_pos _)
  obtain ⟨B,hB,hb⟩ := mixed_compact_bound D M i j e (hc.image hv) hs
  refine ⟨B,hB,fun x η hη => ?_⟩
  rw [← approach_displace]
  exact hb _ (Set.mem_image_of_mem _ hη) _

end Kernel

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p)

/-- The same joint field works simultaneously for all positive
calibrations realizing the given magnetic limit. -/
theorem continuation (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν ζ μ Δ ℓ T C) :
    Continues (D.wightman M) T.kernel := by
  intro k m n i j e
  exact ⟨Kernel.mixed D M i j e, Kernel.differentiable_mixed D M i j e,
    Kernel.mixed_hasBoundaryValue D M i j e,
    fun x y ht => Kernel.mixed_kernel D M i j e hℓ hT x y ht⟩

end Source
end StressTensor.IsingIII.RealTime
end
