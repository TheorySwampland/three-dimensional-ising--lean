module

public import UniqueCFT.Field.Spectrum.Partition
import IsingI.Cluster

/-! Ordered real products are total in the Wightman GNS Hilbert space.
The order-zero product gives exactly the normalized vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction
open scoped InnerProductSpace

variable {n : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

namespace Pair

variable (h : Pair E R)

def sourceMap (n : ℕ) : euclideanPositiveTimeSubmodule (d := 2) n →L[ℂ] space R :=
  h.realization.toContinuousLinearMap.adjoint.comp (osiiPositiveTimeSingleVectorCLM (toOS E) n)

theorem sourceMap_apply (f : Source 2 n) :
    h.sourceMap n ⟨f.f,f.ordered⟩ = h.ket f := by
  apply ext_inner_left ℂ
  intro x
  rw [sourceMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  change ⟪h.realization x,source E f⟫_ℂ = _
  rw [← h.realization_ket, h.realization.inner_map_map]

abbrev wordIndex := Σ n, OrderedTest n

def words (u : wordIndex) : space R := h.word u.2

def wordSpan := (Submodule.span ℂ (Set.range h.words)).topologicalClosure

theorem cut_mem (u : OrderedTest n) (g : Test 2 n) :
    h.sourceMap n (cutMap u g) ∈ h.wordSpan := by
  let L := (h.sourceMap n).comp (cutMap u)
  let S := h.wordSpan.comap L.toLinearMap
  have hc : IsClosed (S : Set (Test 2 n)) :=
    (Submodule.isClosed_topologicalClosure _).preimage L.continuous
  change g ∈ S
  refine hc.closure_subset_iff.mpr ?_ (IsingI.schwartzTensorDensity n g)
  apply Submodule.span_le.mpr
  rintro φ ⟨f,hf⟩
  have he : cutMap u φ =
      (⟨(orderedSource (multiply u f)).f,(orderedSource (multiply u f)).ordered⟩ :
        euclideanPositiveTimeSubmodule (d := 2) n) := Subtype.ext (cut_tensor u f φ hf)
  change h.sourceMap n (cutMap u φ) ∈ h.wordSpan
  rw [he, h.sourceMap_apply]
  exact (Submodule.le_topologicalClosure _)
    (Submodule.subset_span ⟨⟨n,multiply u f⟩,rfl⟩)

theorem ket_mem (f : Source 2 n) : h.ket f ∈ h.wordSpan := by
  rw [← h.sourceMap_apply]
  refine compact_source_induction f (P := fun g => h.sourceMap n g ∈ h.wordSpan)
    h.cut_mem ?_ ?_
  · rw [map_zero]
    exact h.wordSpan.zero_mem
  · intro a b ha hb
    rw [map_add]
    exact h.wordSpan.add_mem ha hb

theorem total_words : Total h.words := by
  intro x
  change x ∈ h.wordSpan
  exact h.total_ket.induction (Submodule.isClosed_topologicalClosure _)
    (fun f => h.ket_mem f.2) h.wordSpan.zero_mem (fun _ _ => h.wordSpan.add_mem)
    (fun c _ => h.wordSpan.smul_mem c) x

theorem word_zero (u : OrderedTest 0) : h.word u = vacuum R := by
  let φ := tensor ([] : List (Letter 2))
  obtain ⟨ψ,hψ⟩ := matches_exists (orderedSource u)
  have he : ψ = φ := by
    apply SchwartzMap.ext
    intro x
    rw [Subsingleton.elim x 0,
      section43TransformComponent_zero_eval_eq 2 ψ _ (orderedSource u).ordered
        (orderedSource u).compact hψ]
    change product u 0 = tensor ([] : List (Letter 2)) 0
    rw [product_apply, tensor_apply ([] : List (Letter 2))]
    simp
  subst ψ
  apply h.realization.injective
  rw [h.realization_word, vacuum, h.realization_vector]
  exact (h.boundary_eq_source hψ).symm

end Pair
end UniqueCFT.GNS.Spectrum.Wick
end
