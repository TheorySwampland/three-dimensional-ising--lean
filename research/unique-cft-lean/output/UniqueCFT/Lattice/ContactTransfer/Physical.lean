module

public import UniqueCFT.Entropy.Contact.Rotate
public import UniqueCFT.Lattice.ContactTransfer.Window
public import UniqueCFT.Lattice.Strip.Window.Physical

/-! The operator input for contact in the physical sampling frame.
Strong comparison words and exterior commutant words may be chosen
separately for each orientation and cell displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep PulseWord.Algebra Geometry.Wedge
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {A B : VonNeumannAlgebra H} {P : ℕ → StripWindow.Pair} {N : ℕ → ℝ}

namespace StripWindow

theorem Recovers.of_conjugate (u : Motion H)
    (h : Recovers P (u Ω) (conjugate u A) (conjugate u B)) : Recovers P Ω A B := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,hi⟩ := h φ hφ b
  exact ⟨ψ,m,hψ,hm,Kosaki.InnerTrials.of_conjugate u hi⟩

theorem Locates.of_conjugate (u : Motion H)
    (h : Locates P (u Ω) (conjugate u A) (conjugate u B)) : Locates P Ω A B := by
  intro φ hφ b
  obtain ⟨ψ,m,hψ,hm,ho⟩ := h φ hφ b
  exact ⟨ψ,m,hψ,hm,Kosaki.OuterTrials.of_conjugate u ho⟩

end StripWindow

namespace ContactTransfer
open StripWindow

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ν : CriticalState}

/-- Local words for actual windows in lattice coordinates. The single
disk in the negative reading is kept whole. -/
structure PhysicalContact (ν : CriticalState) (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (N : ℕ → ℝ) : Prop where
  unit : ‖Ω‖ = 1
  rigid : PlanarRigid Ω M
  inner : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ ⦃r R s⦄,
    DiskProbe r R → Tendsto s atTop (𝓝 r) →
    InteriorWords ν (diskPair R N s ω) μ E Ω (M (rotation ω.1 ⁻¹' ball 0 r))
      (M (rotation ω.1 ⁻¹' R))
  outer : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ ⦃r R s t Q⦄,
    DiskProbe r R → Tendsto s atTop (𝓝 r) → r < t → closure R ⊆ Q → DiskProbe t Q →
    ExteriorWords ν (diskPair R N s ω) μ E Ω (M (rotation ω.1 ⁻¹' ball 0 t))
      (M (rotation ω.1 ⁻¹' Q))
  joint : ∀ (ω : Circle × ℂ), ω.2 ∈ cell → ∀ ⦃r u v L R s⦄,
    0 < r → 0 < u → 0 < v → ArmProbe r u v L R → IsOpen L → IsOpen R →
    Tendsto s atTop (𝓝 r) →
    InteriorWords ν (testPair R (diskAndLeft L N s) N ω) μ E Ω
      (M (rotation ω.1 ⁻¹' R))
      (join (M (rotation ω.1 ⁻¹' ball 0 r)) (M (rotation ω.1 ⁻¹' L)))

theorem PhysicalContact.trials (h : PhysicalContact ν μ E Ω M N) :
    WindowTrials Ω M N where
  inner r R s he hs := by
    filter_upwards [ae_mem_cell] with ω hω
    obtain ⟨u,hu,hm⟩ := h.rigid.rotate ω.1
    have hi := (h.inner ω hω he hs).recovery
    rw [hm _ isOpen_ball isBounded_ball,hm _ he.open_set he.window.bounded] at hi
    apply Recovers.of_conjugate u
    rwa [hu]
  outer r R s t Q he hs ht hq hq' := by
    filter_upwards [ae_mem_cell] with ω hω
    obtain ⟨u,hu,hm⟩ := h.rigid.rotate ω.1
    have ho := (h.outer ω hω he hs ht hq hq').localization
    rw [hm _ isOpen_ball isBounded_ball,hm _ hq'.open_set hq'.window.bounded] at ho
    apply Locates.of_conjugate u
    rwa [hu]
  joint r u v L R s hr hu hv ha hl ho hs := by
    filter_upwards [ae_mem_cell] with ω hω
    obtain ⟨w,hw,hm⟩ := h.rigid.rotate ω.1
    have hi := (h.joint ω hω hr hu hv ha hl ho hs).recovery
    rw [hm _ isOpen_ball isBounded_ball,hm _ hl ha.left.bounded,
      hm _ ho ha.right.bounded,← conjugate_join] at hi
    apply Recovers.of_conjugate w
    rwa [hw]

theorem PhysicalContact.ae_net (h : PhysicalContact ν μ E Ω M N) (hm : PlanarLocal M)
    (hc : ∀ r : ℝ, 0 < r → CircleCover M r) (hN : Tendsto N atTop atTop) :
    ∀ᵐ r : ℝ, 0 < r → StraightNet Ω M r ∧ ∀ s : ℕ → ℝ,
      Tendsto s atTop (𝓝 r) → NetTrials Ω M r N s := by
  have hf := h.trials.finite ν h.unit hN
  filter_upwards [hf.ae_regular h.unit hm.isotone] with r he
  intro hr
  exact ⟨hm.straight h.unit h.rigid (hc r hr),
    fun _ hs => h.trials.net h.unit hf hm (hc r hr) he hr hs⟩

end ContactTransfer
end UniqueCFT
end
