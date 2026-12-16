module

public import UniqueCFT.Analysis.Rigidity.Arc.Denominator
public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Homogeneous equations with explicit finite coefficient sets.
Each word of length n+1 begins with one residual entry and then
chooses, for each remaining factor, a residual entry or the skew entry.
Repetition avoids a choice of ordering on the coordinate set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open scoped Pointwise

variable {R ι : Type} [CommRing R] {n : ℕ}

abbrev Word (ι : Type) (n : ℕ) := ι × (Fin n → Option ι)

namespace Word

def factor (f : ι → R) (h : R) : Option ι → R
  | none => h
  | some i => f i

def term (f : ι → R) (h : R) (p : Word ι n) :=
  f p.1 * ∏ j, factor f h (p.2 j)

omit [CommRing R] in
theorem range_factor (f : ι → R) (h : R) :
    Set.range (factor f h) = Set.range f ∪ {h} := by
  ext x
  constructor
  · rintro ⟨(_|i),rfl⟩
    · exact Or.inr rfl
    exact Or.inl (Set.mem_range_self _)
  rintro (⟨i,rfl⟩|rfl)
  · exact ⟨some i,rfl⟩
  exact ⟨none,rfl⟩

theorem range_term (f : ι → R) (h : R) (n : ℕ) :
    Set.range (term (n := n) f h) = Set.range f * (Set.range f ∪ {h})^n := by
  rw [← range_factor]
  ext x
  rw [Set.mem_mul]
  constructor
  · rintro ⟨p,rfl⟩
    refine ⟨_,Set.mem_range_self p.1,_,Set.mem_pow_iff_prod.mpr ?_,rfl⟩
    exact ⟨fun j => factor f h (p.2 j),fun _ => Set.mem_range_self _,rfl⟩
  rintro ⟨_,⟨i,rfl⟩,y,hy,rfl⟩
  obtain ⟨g,hg,rfl⟩ := Set.mem_pow_iff_prod.mp hy
  choose p hp using hg
  refine ⟨(i,p),?_⟩
  exact congrArg (f i * ·) (Finset.prod_congr rfl (fun j _ => hp j))

theorem span_term (f : ι → R) (h : R) (n : ℕ) :
    Ideal.span (Set.range (term (n := n) f h)) =
      Ideal.span (Set.range f) * (Ideal.span (Set.range f) ⊔ Ideal.span {h})^n := by
  rw [range_term,← Ideal.span_union]
  have he (s : Set R) : Ideal.span s ^ n = Ideal.span (s^n) := Submodule.span_pow _ _
  rw [he,Ideal.span_mul_span]

end Word

/-- The coefficients in the homogeneous equation are unknowns in
the same ring. The exponents and the indexing sets are fixed. -/
theorem dependent_iff_word [Fintype ι] {f : ι → R} {h : R} :
    Dependent f h ↔ ∃ n : ℕ, ∃ a : Word ι n → R,
      (∑ p, a p * Word.term f h p) = h^(n+1) := by
  unfold Dependent
  apply exists_congr
  intro n
  rw [← Word.span_term]
  exact Submodule.mem_span_range_iff_exists_fun R

end UniqueCFT.Rigidity.Arc
end
