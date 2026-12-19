module

public import StressTensor.IsingIII.StarCore.Word.Basic

/-! Affiliation of graph relations passes to their Hilbert adjoints and
to every successive graph step. Pairing against the commutant therefore
uses only the original and adjoint word actions on the chosen vectors. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.StarCore

open UniqueCFT.Entropy.PulseWord.Algebra
open StressTensor.IsingIII.RealTime.Schur
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {G : Submodule ℂ (Double.Space E)} {u : List (Submodule ℂ (Double.Space E))}
    {x y Ω : E}

/-- The adjoint relation is closed, including when the original relation
is not single-valued or densely defined. -/
theorem adjointGraph_closed (G : Submodule ℂ (Double.Space E)) :
    IsClosed (adjointGraph G : Set (Double.Space E)) := by
  have he : (adjointGraph G : Set (Double.Space E)) =
      ⋂ z : Double.Space E, ⋂ (_ : z ∈ G),
        {v : Double.Space E | ⟪z.snd, v.fst⟫_ℂ = ⟪z.fst, v.snd⟫_ℂ} := by
    ext v
    rw [Set.mem_iInter]
    constructor
    · exact fun hv z => Set.mem_iInter.mpr fun hz => hv z hz
    · exact fun hv z hz => Set.mem_iInter.mp (hv z) hz
  rw [he]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => ?_
  exact isClosed_eq
    ((continuous_const (y := z.snd)).inner (𝕜 := ℂ) (Double.proj (H := E) true).continuous)
    ((continuous_const (y := z.fst)).inner (𝕜 := ℂ) (Double.proj (H := E) false).continuous)

/-- Each original graph step is also a step of the double adjoint. -/
theorem le_adjointGraph_adjointGraph (G : Submodule ℂ (Double.Space E)) :
    G ≤ adjointGraph (adjointGraph G) := by
  intro v hv z hz
  have he : ⟪v.snd, z.fst⟫_ℂ = ⟪v.fst, z.snd⟫_ℂ := hz v hv
  change ⟪z.snd, v.fst⟫_ℂ = ⟪z.fst, v.snd⟫_ℂ
  rw [← inner_conj_symm, ← he, inner_conj_symm]

variable [CompleteSpace E] {M : VonNeumannAlgebra E} {B : E →L[ℂ] E}

/-- The commutant is star closed, so testing against its adjoints proves
invariance of the adjoint relation without self-adjointness of the factor. -/
theorem adjointGraph_affiliated (ha : SymmetricGraph.Affiliated G M) :
    SymmetricGraph.Affiliated (adjointGraph G) M := by
  intro T hT v hv z hz
  have he := hv _ (ha (star T) (star_mem hT) z hz)
  change ⟪(star T) z.snd, v.fst⟫_ℂ = ⟪(star T) z.fst, v.snd⟫_ℂ at he
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left] at he
  exact he

theorem Acts.commutant (hu : Acts u x y) (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M)
    (hB : B ∈ M.commutant) : Acts u (B x) (B y) := by
  induction u generalizing y with
  | nil => exact acts_nil.mpr (congrArg B (acts_nil.mp hu))
  | cons G u ih =>
    obtain ⟨t, ht, hty⟩ := acts_cons.mp hu
    exact acts_cons.mpr ⟨B t, ih ht (fun L hL => ha L (List.mem_cons_of_mem G hL)),
      ha G List.mem_cons_self B hB _ hty⟩

theorem ActsStar.commutant (hu : ActsStar u x y)
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M) (hB : B ∈ M.commutant) :
    ActsStar u (B x) (B y) := by
  rw [actsStar_iff_reverse] at hu ⊢
  refine hu.commutant (M := M) (fun G hG => ?_) hB
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hG
  exact adjointGraph_affiliated (ha L (List.mem_reverse.mp hL))

/-- The input vectors can be different and the commutant operator need
not be self-adjoint. -/
theorem Acts.commutant_pair {a b : E} (hu : Acts u a b) (hs : ActsStar u x y)
    (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M) (hB : B ∈ M.commutant) :
    ⟪B x, b⟫_ℂ = ⟪y, (star B) a⟫_ℂ := by
  have he := hu.pair (hs.commutant ha hB)
  rw [← inner_conj_symm, he, inner_conj_symm, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

theorem word_pair_star (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M)
    (hx : Acts u Ω x) (hy : ActsStar u Ω y) :
    ∀ B ∈ M.commutant, ⟪B Ω, x⟫_ℂ = ⟪y, (star B) Ω⟫_ℂ :=
  fun _ hB => hx.commutant_pair hy ha hB

/-- Vacuum pairing with every bounded self-adjoint commutant reading. -/
theorem word_pair (ha : ∀ G ∈ u, SymmetricGraph.Affiliated G M)
    (hx : Acts u Ω x) (hy : ActsStar u Ω y) :
    ∀ B ∈ M.commutant, IsSelfAdjoint B → ⟪B Ω, x⟫_ℂ = ⟪y, B Ω⟫_ℂ := by
  intro B hB hself
  rw [word_pair_star ha hx hy B hB, hself.star_eq]

end StressTensor.IsingIII.StarCore
end
