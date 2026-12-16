module

public import UniqueCFT.Lattice.Report.Arc.TaylorVectorProduct

/-! Product evaluation on finite arcs. Terms of total degree at
least the order of the algebra vanish individually. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct
open scoped TensorProduct Classical

variable {A E F G : Type} [CommRing A] [Algebra ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

namespace Jet

theorem vector_triangle {V : Type} [AddCommMonoid V] (a : ℕ → ℕ → V) (n : ℕ) :
    (∑ l ∈ Finset.range n, ∑ k ∈ Finset.range (l+1), a k (l-k)) =
      ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n-k), a k j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    have h : (∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (n-k), a k j) =
        ∑ k ∈ Finset.range (n+1), ∑ j ∈ Finset.range (n-k), a k j := by
      rw [Finset.sum_range_succ,Nat.sub_self,Finset.sum_range_zero,add_zero]
    rw [h,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [show n+1-k = n-k+1 by simp only [Finset.mem_range] at hk; omega,Finset.sum_range_succ]

variable [FiniteDimensional ℝ A] (b : Base A) (q : A ⊗[ℝ] E)

theorem ideal_factor {n : ℕ} (r : Fin n → Slots A) :
    ((n.factorial:ℝ)⁻¹ • ∏ k, infinitesimal b (r k)) ∈ b.ideal ^ n := by
  rw [Algebra.smul_def]
  apply Ideal.mul_mem_left
  have hm (i : Fin n) (_ : i ∈ Finset.univ) : infinitesimal b (r i) ∈ b.ideal :=
    residue_infinitesimal b (r i)
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
    Ideal.prod_mem_prod (I := fun _ => b.ideal) hm

theorem vector_vanishes {i j : ℕ} (h : b.order ≤ i+j)
    (f : E → F →L[ℝ] G) (g : E → F) :
    linearAction (vector b q f i) (vector b q g j) = 0 := by
  simp only [vector,map_sum,LinearMap.sum_apply,linearAction_apply]
  refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun t _ => ?_
  have ha := Ideal.mul_mem_mul (ideal_factor b t) (ideal_factor b r)
  rw [← pow_add] at ha
  have hb : _ ∈ b.ideal ^ b.order := Ideal.pow_le_pow_right h ha
  rw [Base.ideal,b.nil,Ideal.mem_bot] at hb
  rw [hb,zero_tmul]

end Jet

variable [FiniteDimensional ℝ A] [CompleteSpace F] [CompleteSpace G]
    (b : Base A) (q : A ⊗[ℝ] E)

theorem taylorValue_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient b.residue.toLinearMap q)) :
    taylorValue b q (fun x => f x (g x)) =
      linearAction (taylorValue b q f) (taylorValue b q g) := by
  simp only [taylorValue,Jet.vector_apply b q _ hf hg]
  rw [Jet.vector_triangle (fun i j => linearAction (Jet.vector b q f i) (Jet.vector b q g j)),
    map_sum (linearAction : A ⊗[ℝ] (F →L[ℝ] G) →ₗ[A] A ⊗[ℝ] F →ₗ[A] A ⊗[ℝ] G),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j _ hj => ?_
  exact Jet.vector_vanishes b q (by simp only [Finset.mem_range] at hj; omega) f g

end UniqueCFT.Report.Arc
end
