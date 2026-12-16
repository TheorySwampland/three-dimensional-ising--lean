module

public import UniqueCFT.Entropy.Mutual.ExteriorMarginal

/-! Normalization of postselection, including the scalar that appears
when the local subsystem is empty. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix MeasureTheory
open scoped ComplexOrder Kronecker

variable {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    {s v b : Finset ι}

def mass (v b : Finset ι) (T : Matrix (Pattern b) (Pattern b) ℂ) : ℂ :=
  selected ν v b T ∅ (fun _ => false) (fun _ => false)

theorem mass_trace (hb : Disjoint s b) (hv : s ∪ b ⊆ v) (T : Matrix (Pattern b) (Pattern b) ℂ) :
    mass ν v b T = (post (finiteJoint ν v hb) T).trace := by
  let e := split (show Disjoint (∅ : Finset ι) s by simp) (Finset.empty_union s)
  rw [mass, selected_marginal ν (show Disjoint (∅ : Finset ι) s by simp)
    (Finset.empty_union s) hb hv, selected_eq ν hb, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ => ?_
  have he : e.symm ((fun _ => false),x) = x := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [he, Matrix.diag_apply]

theorem mass_bound (hv : b ⊆ v) {T : Matrix (Pattern b) (Pattern b) ℂ} (hT : Effect T) :
    ‖mass ν v b T‖ ≤ 1 := by
  obtain ⟨hp, hd⟩ := selected_order ν (show Disjoint (∅ : Finset ι) b by simp)
    (by simpa using hv : ∅ ∪ b ⊆ v) hT
  let x : Pattern (∅ : Finset ι) := fun _ => false
  obtain ⟨h₁,h₂⟩ := Complex.nonneg_iff.mp (hp.diag_nonneg (i := x))
  have hh := (Complex.nonneg_iff.mp (hd.diag_nonneg (i := x))).1
  simp only [Matrix.sub_apply, Matrix.map_apply, reduction_diag, cylinder_empty,
    MeasureTheory.probReal_univ, Complex.ofReal_one, Complex.sub_re, Complex.one_re, sub_nonneg] at hh
  have he : mass ν v b T = ((selected ν v b T ∅ x x).re : ℂ) := by
    exact Complex.ext rfl h₂.symm
  rw [he, Complex.norm_of_nonneg h₁]
  exact hh

variable {A B : Type*} [Fintype A] [Fintype B]

theorem post_centered (ρ : Matrix (A × B) (A × B) ℝ) (T : Matrix B B ℂ) (x y : A) :
    post (ρ - product ρ) T x y =
      post ρ T x y - (post ρ T).trace * (traceRight ρ x y : ℂ) := by
  simp only [post_apply, product, Matrix.sub_apply, Matrix.kroneckerMap_apply, Complex.ofReal_sub,
    Complex.ofReal_mul, sub_mul, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply,
    traceLeft_apply, Complex.ofReal_sum]
  apply congrArg (_ - ·)
  conv_rhs =>
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => by ring

end UniqueCFT.Entropy.Mutual.Remote
end
