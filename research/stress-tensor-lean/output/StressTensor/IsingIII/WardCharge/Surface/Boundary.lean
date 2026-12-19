module

public import StressTensor.IsingIII.WardCharge.Surface.Region
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! A pair of nested compact tests isolates a boundary while avoiding
a finite family of insertions. No regularity of the boundary is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Surface

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

/-- The first open neighborhood gives the plateau and the second gives
the support. Both closures stay inside the prescribed open set. -/
theorem compact_plateau {K U : Set (Point 2)} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : RealTest, HasCompactSupport (χ : Point 2 → ℝ) ∧
      tsupport (χ : Point 2 → ℝ) ⊆ U ∧
      ∀ u ∈ K, (χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1 := by
  obtain ⟨V,hV,hKV,hVU,hcV⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨W,hW,hVW,hWU,hcW⟩ := exists_open_between_and_isCompact_closure hcV hU hVU
  obtain ⟨f,hd,_,hf,he⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := ⊤) hW isClosed_closure hVW
  have hs : tsupport f = closure W := congrArg closure hf
  have hc : HasCompactSupport f := by rwa [HasCompactSupport, hs]
  refine ⟨hc.toSchwartzMap hd, hc, hs.subset.trans hWU, fun u hu => ?_⟩
  filter_upwards [hV.mem_nhds (hKV hu)] with z hz
  exact (he z).mp (subset_closure hz)

/-- The inner test vanishes outside U and the outer test is one near
its closure. At every insertion both tests are locally constant with
the same value, determined by the position relative to U. -/
theorem boundary_cutoff {U P : Set (Point 2)} (hU : IsOpen U) (hc : IsCompact (closure U))
    (hp : P.Finite) (hs : ∀ u ∈ P, u ∉ frontier U) :
    ∃ χ ψ : RealTest, HasCompactSupport (χ : Point 2 → ℝ) ∧
      HasCompactSupport (ψ : Point 2 → ℝ) ∧ tsupport (χ : Point 2 → ℝ) ⊆ U ∧
      (∀ u ∈ closure U, (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1) ∧
      ∀ u ∈ P, ((χ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => U.indicator (fun _ => (1 : ℝ)) u) ∧
        ((ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => U.indicator (fun _ => (1 : ℝ)) u) := by
  have hout : closure U ⊆ (P \ U)ᶜ := by
    intro u hu hup
    apply hs u hup.1
    rw [hU.frontier_eq]
    exact ⟨hu,hup.2⟩
  obtain ⟨χ,hχ,hχU,hχP⟩ := compact_plateau (hp.inter_of_left U).isCompact hU
    Set.inter_subset_right
  obtain ⟨ψ,hψ,hψP,hψU⟩ := compact_plateau hc hp.sdiff.isClosed.isOpen_compl hout
  refine ⟨χ,ψ,hχ,hψ,hχU,hψU,fun u hu => ?_⟩
  by_cases h : u ∈ U
  · rw [Set.indicator_of_mem h]
    exact ⟨hχP u ⟨hu,h⟩,hψU u (subset_closure h)⟩
  rw [Set.indicator_of_notMem h]
  exact ⟨notMem_tsupport_iff_eventuallyEq.mp (fun hm => h (hχU hm)),
    notMem_tsupport_iff_eventuallyEq.mp (fun hm => hψP hm ⟨hu,h⟩)⟩

end StressTensor.IsingIII.WardCharge.Surface
end
