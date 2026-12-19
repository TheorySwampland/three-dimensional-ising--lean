module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Cut.Boundary
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Group.Quotient

/-! Closed linear relations propagate from compact real tensors into
the full strict forward tube. The argument tests the quotient by the
relation, without applying an unbounded operator to a tube value. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.WightmanAxiom
open QFTModel.Ising3D
open scoped Topology InnerProductSpace

namespace WeakEdge

variable {n : ℕ} {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {Ψ Φ : ComplexConfig 2 n → E} {ψ φ : (Fin n → RealTest) → E}

theorem add (hΨ : WeakEdge Ψ ψ) (hΦ : WeakEdge Φ φ) :
    WeakEdge (fun z => Ψ z + Φ z) (fun f => ψ f + φ f) := by
  constructor
  · intro L
    simp only [map_add]
    exact (hΨ.holo L).add (hΦ.holo L)
  · intro L f hf η hη
    simp only [map_add, add_mul]
    refine ((hΨ.limit L f hf η hη).add (hΦ.limit L f hf η hη)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_add (hΨ.integrable L hf hη hε) (hΦ.integrable L hf hη hε)).symm

theorem smul (hΨ : WeakEdge Ψ ψ) (c : ℂ) :
    WeakEdge (fun z => c • Ψ z) (fun f => c • ψ f) :=
  hΨ.map (c • ContinuousLinearMap.id ℂ E)

/-- Finite sums of varied words have the corresponding sum of real edges. -/
theorem sum {ι : Type*} {F : ι → ComplexConfig 2 n → E} {w : ι → (Fin n → RealTest) → E}
    (s : Finset ι) (h : ∀ i ∈ s, WeakEdge (F i) (w i)) :
    WeakEdge (fun z => ∑ i ∈ s, F i z) (fun f => ∑ i ∈ s, w i f) := by
  constructor
  · intro L
    simp only [map_sum]
    rw [show (fun z => ∑ i ∈ s, L (F i z)) = ∑ i ∈ s, (fun z => L (F i z)) by
      funext z
      rw [Finset.sum_apply]]
    exact DifferentiableOn.sum fun i hi => (h i hi).holo L
  · intro L f hf η hη
    simp only [map_sum, Finset.sum_mul]
    refine (tendsto_finsetSum s (fun i hi => (h i hi).limit L f hf η hη)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integral_finsetSum s (fun i hi => (h i hi).integrable L hf hη hε)).symm

theorem pair {F : ComplexConfig 2 n → G} {w : (Fin n → RealTest) → G}
    (hΨ : WeakEdge Ψ ψ) (hF : WeakEdge F w) :
    WeakEdge (fun z => (Ψ z, F z)) (fun f => (ψ f, w f)) := by
  simpa only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk, add_zero, zero_add] using
    (hΨ.map (ContinuousLinearMap.inl ℂ E G)).add (hF.map (ContinuousLinearMap.inr ℂ E G))

/-- A weak edge in a closed complex subspace remains in that subspace. -/
theorem mem_submodule (hΨ : WeakEdge Ψ ψ) (S : Submodule ℂ E)
    (hS : IsClosed (S : Set E))
    (he : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → ψ f ∈ S)
    {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) : Ψ z ∈ S := by
  let _ : IsClosed (S : Set E) := hS
  have hq (x : E) : S.mkQL x = 0 ↔ x ∈ S := Submodule.Quotient.mk_eq_zero _
  apply (hq _).mp
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℂ)
  intro L
  refine UniqueCFT.Tube.zero_of_real_tensors (hΨ.holo (L.comp S.mkQL)) ?_ z hz
  intro f hf η hη
  simpa only [ContinuousLinearMap.comp_apply, (hq _).mpr (he f hf), map_zero] using
    hΨ.limit (L.comp S.mkQL) f hf η hη

/-- The two boundary values are independent. Only their real test
values have to satisfy the closed relation. -/
theorem mem_closed {F : ComplexConfig 2 n → G} {w : (Fin n → RealTest) → G}
    (hΨ : WeakEdge Ψ ψ) (hF : WeakEdge F w) (S : Submodule ℂ (E × G))
    (hS : IsClosed (S : Set (E × G)))
    (he : ∀ f : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(f i)) → (ψ f, w f) ∈ S)
    {z : ComplexConfig 2 n} (hz : z ∈ forwardTube 2 n) : (Ψ z, F z) ∈ S :=
  (hΨ.pair hF).mem_submodule S hS he hz

end WeakEdge
end StressTensor.IsingIII.WardCharge.Observable.Local
end
