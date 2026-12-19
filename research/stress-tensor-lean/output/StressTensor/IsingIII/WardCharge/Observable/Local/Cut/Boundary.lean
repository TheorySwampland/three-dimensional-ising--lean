module

public import UniqueCFT.Conformal.Tube.RealBoundary
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! Weak boundary values of vector words. Only compact real tensor
tests are used, so each letter can be evaluated on the common domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology InnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A vector tube and its real edge, tested by continuous linear functionals.
The edge records products of real test functions one letter at a time. -/
structure WeakEdge (Ψ : ComplexConfig 2 n → E) (ψ : (Fin n → RealTest) → E) : Prop where
  holo : ∀ L : E →L[ℂ] ℂ, DifferentiableOn ℂ (fun z => L (Ψ z)) (forwardTube 2 n)
  limit : ∀ (L : E →L[ℂ] ℂ) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
    ∀ η : Config 2 n, ForwardDirection η →
      Tendsto (fun ε : ℝ => ∫ x, L (Ψ (approach x η ε)) * ∏ i, (f i (x i) : ℂ))
        (𝓝[>] 0) (𝓝 (L (ψ f)))

namespace WeakEdge

variable {Ψ : ComplexConfig 2 n → E} {ψ : (Fin n → RealTest) → E}

/-- A compactly supported complex joint test for a real tensor. -/
theorem compact_tensor {f : Fin n → RealTest} (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ u : Test 2 n, (∀ x, u x = ∏ i, (f i (x i) : ℂ)) ∧ HasCompactSupport ⇑u := by
  let g (i : Fin n) := SchwartzMap.postcompCLM Complex.ofRealCLM (f i)
  have hg (i) : HasCompactSupport ⇑(g i) :=
    (hf i).comp_left (g := Complex.ofReal) Complex.ofReal_zero
  exact IsingI.exists_compact_tensor g hg

theorem integrable (h : WeakEdge Ψ ψ) (L : E →L[ℂ] ℂ) {f : Fin n → RealTest}
    (hf : ∀ i, HasCompactSupport ⇑(f i)) {η : Config 2 n} (hη : ForwardDirection η)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x => L (Ψ (approach x η ε)) * ∏ i, (f i (x i) : ℂ)) := by
  obtain ⟨u, hu, hc⟩ := compact_tensor hf
  simpa only [hu] using IsingI.integrable_approach_compact (h.holo L) hη hε hc

/-- Restriction of a joint-test boundary value to products of real tests. -/
theorem of_boundary (p : Test 2 n → E)
    (h : ∀ L : E →L[ℂ] ℂ, UniqueCFT.Tube.Boundary (fun z => L (Ψ z)) (fun u => L (p u)))
    (hp : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → ∀ u : Test 2 n,
      (∀ x, u x = ∏ i, (f i (x i) : ℂ)) → p u = ψ f) : WeakEdge Ψ ψ := by
  refine ⟨fun L => (h L).holo, fun L f hf η hη => ?_⟩
  obtain ⟨u, hu, hc⟩ := compact_tensor hf
  simpa only [hu, hp f hf u hu] using (h L).limit u hc η hη

/-- Fixed continuous linear operations preserve both weak tube data. -/
theorem map {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (h : WeakEdge Ψ ψ) (A : E →L[ℂ] G) :
    WeakEdge (fun z => A (Ψ z)) (fun f => A (ψ f)) :=
  ⟨fun L => h.holo (L.comp A), fun L => h.limit (L.comp A)⟩

/-- In a Hilbert space, testing against fixed left vectors suffices. -/
theorem of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : ComplexConfig 2 n → H} {w : (Fin n → RealTest) → H}
    (hd : ∀ a : H, DifferentiableOn ℂ (fun z => ⟪a, F z⟫_ℂ) (forwardTube 2 n))
    (hl : ∀ (a : H) (f : Fin n → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      ∀ η : Config 2 n, ForwardDirection η →
        Tendsto (fun ε : ℝ => ∫ x, ⟪a, F (approach x η ε)⟫_ℂ * ∏ i, (f i (x i) : ℂ))
          (𝓝[>] 0) (𝓝 ⟪a, w f⟫_ℂ)) : WeakEdge F w := by
  constructor
  · intro L
    obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective L
    exact hd a
  · intro L
    obtain ⟨a, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective L
    exact hl a

end WeakEdge
end StressTensor.IsingIII.WardCharge.Observable.Local
end
