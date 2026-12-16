module

public import UniqueCFT.Lattice.Report.Null.Order.Cutoff
public import UniqueCFT.Lattice.Report.Null.Order.Matrix
public import UniqueCFT.Lattice.Report.Null.Order.Lower

/-! At the next ideal layer, the non-scalar part of the outer
operator only sees the already controlled lower coefficients of
the inner output. The inner radius is a fixed root of the outer one. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Truncation

open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Base A} {S : ℕ → Set (Bundle A Y)} {P R : ℕ → Module.End A (Bundle A Y)} {k : ℕ}

def Layer (B : Base A) (S : ℕ → Set (Bundle A Y))
    (P : ℕ → Module.End A (Bundle A Y)) (k : ℕ) : Prop :=
  ∀ l : A →ₗ[ℝ] ℝ, B.annihilates k l → Cuts S (fun x j => coefficient l (P j x))

omit [FiniteDimensional ℝ A] in
theorem initial (B : Base A) (S : ℕ → Set (Bundle A Y))
    (P : ℕ → Module.End A (Bundle A Y)) : Layer B S P 0 := by
  intro l hl d p
  refine ⟨0,fun x _ => ?_⟩
  have hz (j : ℕ) : coefficient l (P j x) = 0 :=
    Base.coefficient_zero (B := B) (by rw [B.layer_zero]; exact Submodule.mem_top) hl
  simp only [hz]
  exact Bound.zero Y d p

theorem Layer.error (h : Layer B S P k) (ha : Antitone S)
    (hr : ∀ j, B.Small 1 (R j)) (hg : MatrixControl R) (L : ℕ)
    {l : A →ₗ[ℝ] ℝ} (hl : B.annihilates (k+1) l) :
    Cuts S (fun x j => coefficient l (R j (P (inner L j) x))) := by
  obtain ⟨t,ht,he⟩ := lower_projection B k
  let b := Module.finBasis ℝ A
  let F := fun i (x : Bundle A Y) j =>
    coefficient l (R j (b i ⊗ₜ[ℝ] coefficient ((b.coord i).comp t) (P (inner L j) x)))
  have hf (i) : Cuts S (F i) := (h _ (ht (b.coord i))).inner_map (hg l (b i)) L
  have hs := Cuts.sum ha Finset.univ F hf
  have hu (x : Bundle A Y) (j : ℕ) :
      (∑ i, F i x j) = coefficient l (R j (P (inner L j) x)) := by
    simp only [F,←coefficient_comp,←map_sum,reassemble]
    exact (lower_entry (t := t) (fun z => he z) (hr j) hl _).symm
  simp_rw [hu] at hs
  exact hs

theorem Layer.uniform (h : Layer B S P B.order) (ha : Antitone S) (d p : ℕ) :
    ∃ D : ℕ, ∀ x ∈ S D, ∀ l : A →ₗ[ℝ] ℝ, Bound d p (fun j => coefficient l (P j x)) := by
  let b := Module.finBasis ℝ A
  have hv (i) : B.annihilates B.order (b.coord i) := by
    intro c hc
    rw [Base.ideal,B.nil,Ideal.mem_bot] at hc
    rw [hc,map_zero]
  choose D hD using fun i => h _ (hv i) d p
  refine ⟨Finset.univ.sup D,fun x hx l => ?_⟩
  have hs (i) := (hD i x (ha (Finset.le_sup (f := D) (Finset.mem_univ i)) hx)).smul (l (b i))
  let F := fun i j => l (b i) • coefficient (b.coord i) (P j x)
  have he (j : ℕ) : (∑ i, F i j) = coefficient l (P j x) := by
    simpa only [F,map_sum,coefficient_tmul] using congrArg (coefficient l) (reassemble b (P j x))
  have ht := Bound.sum Finset.univ F hs
  simp_rw [he] at ht
  exact ht

end UniqueCFT.Report.Null.Truncation
end
