module

public import UniqueCFT.Analysis.Modular.Limit.Core

/-!
# Decreasing limits of standard von Neumann algebras

A cofinal family of upper bounds suffices for the exterior side. It
is not necessary that the moving algebras themselves be ordered.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Filter
open scoped Topology

variable {ι κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {N : ι → VonNeumannAlgebra E} {B : κ → VonNeumannAlgebra E}
    {Ω : E} {l : Filter ι}

def intersection (B : κ → VonNeumannAlgebra E) : VonNeumannAlgebra E where
  toStarSubalgebra := ⨅ j, (B j).toStarSubalgebra
  centralizer_centralizer' := by
    let U : Set (E →L[ℂ] E) := ↑(⨅ j, (B j).toStarSubalgebra)
    change U.centralizer.centralizer = U
    refine Set.Subset.antisymm ?_ Set.subset_centralizer_centralizer
    intro T hT
    apply StarSubalgebra.mem_iInf.mpr
    intro j
    have hs : U ⊆ (B j : Set (E →L[ℂ] E)) :=
      fun _ h => StarSubalgebra.mem_iInf.mp h j
    have he := Set.centralizer_subset (Set.centralizer_subset hs) hT
    rw [VonNeumannAlgebra.centralizer_centralizer] at he
    exact he

theorem mem_of_glb (h : IsGLB (Set.range B) M) {A : E →L[ℂ] E}
    (ha : ∀ j, A ∈ B j) : A ∈ M := by
  have hi : intersection B ≤ M := by
    apply h.2
    rintro _ ⟨j, rfl⟩ T hT
    exact (StarSubalgebra.mem_iInf (S := fun j => (B j).toStarSubalgebra)).mp hT j
  exact hi ((StarSubalgebra.mem_iInf (S := fun j => (B j).toStarSubalgebra)).mpr ha)

/-- Operators that belong to every sufficiently late algebra. -/
def eventual (N : ι → VonNeumannAlgebra E) (l : Filter ι) :
    StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := {A | ∀ᶠ i in l, A ∈ N i}
  mul_mem' h k := (h.and k).mono (fun _ hi => mul_mem hi.1 hi.2)
  add_mem' h k := (h.and k).mono (fun _ hi => add_mem hi.1 hi.2)
  algebraMap_mem' x := Eventually.of_forall fun i => (N i).toStarSubalgebra.algebraMap_mem x
  star_mem' h := h.mono (fun _ hi => star_mem hi)

theorem eventual_inner (h : CoreFor (eventual N l) M) (Ω : E) :
    localSpace M Ω ≤ innerLimit (fun i => localSpace (N i) Ω) l := by
  apply h.local
  intro A hA hsa
  exact innerLimit_of_eventually
    ((show ∀ᶠ i in l, A ∈ N i from hA).mono fun _ h => selfAdjoint_mem h hsa Ω)

theorem commutant_core (h : IsGLB (Set.range B) M) (hu : ∀ j, ∀ᶠ i in l, N i ≤ B j) :
    CoreFor (eventual (fun i => (N i).commutant) l) M.commutant := by
  intro T hT
  rw [VonNeumannAlgebra.commutant_commutant]
  apply mem_of_glb h
  intro j
  rw [← VonNeumannAlgebra.commutant_commutant (B j)]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro A hA
  apply hT
  filter_upwards [hu j] with i hi
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun P hP =>
    VonNeumannAlgebra.mem_commutant_iff.mp hA P (hi hP)

theorem decreasing_motion {N : ℕ → VonNeumannAlgebra E}
    (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hm : Antitone N) (hl : IsGLB (Set.range N) M)
    (t : ℝ) (x : E) :
    Tendsto (fun i => motion (standard (k i) (k' i)) t x) atTop
      (𝓝 (motion (standard h h') t x)) := by
  apply algebra_motion_limit
  · intro y hy
    exact innerLimit_of_eventually (Eventually.of_forall fun i =>
      localSpace_mono (hl.1 ⟨i, rfl⟩) Ω hy)
  · exact eventual_inner (commutant_core hl
      (fun j => (eventually_ge_atTop j).mono fun _ hi => hm hi)) Ω

end UniqueCFT.Modular
end
