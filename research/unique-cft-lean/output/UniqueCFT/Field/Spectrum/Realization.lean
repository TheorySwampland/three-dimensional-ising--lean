module

public import UniqueCFT.Field.Spectrum.Boundary
public import UniqueCFT.Field.Spectrum.Gram
import IsingI.Cluster

/-! The real Schwartz word representation sits isometrically in the OS
Hilbert space. Joint Schwartz tests land in this same closed subspace by
real tensor density. In particular each compact ordered Euclidean vector
has a preimage in the original GNS representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d n : ℕ} [NeZero d] {E : Euclidean d} {R : WightmanFamily d} (h : Pair E R)

theorem Pair.boundary_gram :
    SameGram (vector R) (fun u => h.boundary (tensor u)) := by
  intro u v
  rw [h.inner_boundary, inner_vector, moment_reverse_append]

def Pair.realization : space R →ₗᵢ[ℂ] Hilbert E :=
  h.boundary_gram.isometry (total_words R)

theorem Pair.realization_vector (u : List (Letter d)) :
    h.realization (vector R u) = h.boundary (tensor u) :=
  h.boundary_gram.isometry_apply (total_words R) u

theorem Pair.boundary_cast {k : ℕ} (e : k = n) (φ : Test d k) (ψ : Test d n)
    (hφ : ∀ x : Config d k, φ x = ψ (fun i => x (Fin.cast e.symm i))) :
    h.boundary φ = h.boundary ψ := by
  subst n
  exact congrArg h.boundary (SchwartzMap.ext hφ)

theorem Pair.realization_ofFn (f : Fin n → Letter d) (φ : Test d n)
    (hφ : ∀ x, φ x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    h.realization (vector R (List.ofFn f)) = h.boundary φ := by
  rw [h.realization_vector]
  refine h.boundary_cast List.length_ofFn _ _ (fun x => ?_)
  rw [tensor_apply, hφ, Complex.ofReal_prod,
    ← Equiv.prod_comp (finCongr (List.length_ofFn (f := f)))]
  simp only [List.get_ofFn, finCongr_apply, Fin.cast_cast, Fin.cast_refl, id_eq]

namespace Pair

variable {E : Euclidean 2} {R : WightmanFamily 2} (h : Pair E R)

theorem boundary_mem_range (φ : Test 2 n) : h.boundary φ ∈ Set.range h.realization := by
  let S : Submodule ℂ (Test 2 n) := h.realization.toLinearMap.range.comap
    (h.boundaryMap n).toLinearMap
  have hc : IsClosed (S : Set (Test 2 n)) :=
    h.realization.isometry.isClosedEmbedding.isClosed_range.preimage (h.boundaryMap n).continuous
  have hd := IsingI.schwartzTensorDensity n
  change φ ∈ S
  refine hc.closure_subset_iff.mpr ?_ (hd φ)
  apply Submodule.span_le.mpr
  rintro ψ ⟨f,hf⟩
  exact ⟨vector R (List.ofFn f),h.realization_ofFn f ψ hf⟩

theorem source_mem_range (f : Source 2 n) : source E f ∈ Set.range h.realization := by
  obtain ⟨φ,hφ⟩ := matches_exists f
  rw [← h.boundary_eq_source hφ]
  exact h.boundary_mem_range φ

/-- The Euclidean ket inside the Hilbert space of the actual Wightman family. -/
def ket (f : Source 2 n) : space R := (h.source_mem_range f).choose

theorem realization_ket (f : Source 2 n) : h.realization (h.ket f) = source E f :=
  (h.source_mem_range f).choose_spec

theorem inner_ket {m : ℕ} (f : Source 2 n) (g : Source 2 m) :
    ⟪h.ket f,h.ket g⟫_ℂ = ⟪source E f,source E g⟫_ℂ := by
  rw [← h.realization.inner_map_map, h.realization_ket, h.realization_ket]

theorem total_ket : Total (fun f : Σ n, Source 2 n => h.ket f.2) := by
  let S := Submodule.span ℂ (Set.range fun f : Σ n, Source 2 n => h.ket f.2)
  change Dense (S : Set (space R))
  intro x
  change x ∈ S.topologicalClosure
  refine (total_words R).induction S.isClosed_topologicalClosure (fun u => ?_)
    S.topologicalClosure.zero_mem (fun _ _ => S.topologicalClosure.add_mem)
    (fun c _ => S.topologicalClosure.smul_mem c) x
  obtain ⟨p,f,_,_,hf⟩ := h.boundary_spec (tensor u)
  have ht : Filter.Tendsto (fun i => h.ket (f i)) Filter.atTop (nhds (vector R u)) := by
    apply h.realization.isometry.isEmbedding.tendsto_nhds_iff.mpr
    simp only [Function.comp_def, h.realization_ket, h.realization_vector]
    exact hf
  exact S.isClosed_topologicalClosure.mem_of_tendsto ht (Filter.Eventually.of_forall fun i =>
    S.le_topologicalClosure (Submodule.subset_span ⟨⟨_,f i⟩,rfl⟩))

end Pair
end UniqueCFT.GNS.Spectrum.Wick
end
