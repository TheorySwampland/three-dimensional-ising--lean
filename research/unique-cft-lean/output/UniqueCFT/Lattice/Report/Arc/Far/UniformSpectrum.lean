module

public import UniqueCFT.Lattice.Report.Arc.Far.UniformProject
public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum

/-! One finite spectral subtraction controls every insertion
uniformly, including insertions whose sites vary with scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open Null Resampling
open scoped Classical TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A] [Fintype Y]
    {b : Base A} {w : Radial.Weight} {a : Y} {q : A ⊗[ℝ] Radial.Space Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {L : ∀ e, Local A Y →ₗ[A] Mark A (E e)}
    {M : ∀ e, Mark A (E e) →ₗ[A] Local A Y}

theorem Spectrum.uniform (h : Spectrum (E := fun e => Mark A (E e)) b w a q L M)
    (hL : let _ := localTopology Y; ∀ e, ScalarRead (L e)) (d p : ℕ) :
    ∃ s : Finset ℝ, ∃ K : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ V (k : ℕ), (1+(k:ℝ))^d *
      total p (project b w a q k (V - ∑ e ∈ s, M e (L e V))) ≤ C * total K V := by
  obtain ⟨s,hs⟩ := h.finite d p
  have hu (V) := hs (V - ∑ e ∈ s, M e (L e V))
    (expand_remaining h.section_eq h.orthogonal V (fun _ he hn => (hn he).elim))
  let e := Module.finBasis ℝ A
  choose t C hC hh using fun i => uniform_project hL hu (e.coord i)
  refine ⟨s,Finset.univ.sup t,∑ i, C i,Finset.sum_nonneg fun i _ => hC i,fun V k => ?_⟩
  rw [total,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact (hh i V k).trans (mul_le_mul_of_nonneg_left (total_mono (Finset.le_sup hi) V) (hC i))

end UniqueCFT.Report.Arc.Far
end
