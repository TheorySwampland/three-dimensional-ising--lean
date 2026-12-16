module

public import UniqueCFT.Lattice.Report.Arc.TaylorStep
import Mathlib.Tactic.Ring

/-! Product formula for finite arc evaluation. The two terms of the
Leibniz rule split the total degree between the differentiated factors.
Terms outside the triangular sum lie in the zero ideal power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E : Type} [CommRing A] [Algebra ℝ A]

namespace Jet

theorem merge (a b : ℕ → A) (n : ℕ) :
    ((n:ℝ)+1) • (∑ k ∈ Finset.range (n+2), a k * b (n+1-k)) =
      ∑ k ∈ Finset.range (n+1),
        ((((k:ℝ)+1) • a (k+1)) * b (n-k) + a k * ((((n-k:ℕ):ℝ)+1) • b (n-k+1))) := by
  let u (k : ℕ) := (k:ℝ) • (a k * b (n+1-k))
  let v (k : ℕ) := ((n+1-k:ℕ):ℝ) • (a k * b (n+1-k))
  have h (k : ℕ) (hk : k ∈ Finset.range (n+2)) :
      ((n:ℝ)+1) • (a k * b (n+1-k)) = u k + v k := by
    have he : (n:ℝ)+1 = (k:ℝ) + ((n+1-k:ℕ):ℝ) := by
      exact_mod_cast (show n+1 = k + (n+1-k) by simp only [Finset.mem_range] at hk; omega)
    rw [he,add_smul]
  rw [Finset.smul_sum,Finset.sum_congr rfl h,Finset.sum_add_distrib,
    Finset.sum_range_succ' u,Finset.sum_range_succ v]
  rw [show u 0 = 0 by simp [u],show v (n+1) = 0 by simp [v],add_zero,add_zero,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he : n+1-k = n-k+1 := by simp only [Finset.mem_range] at hk; omega
  simp only [u,v,Nat.add_sub_add_right,he,Nat.cast_add,Nat.cast_one,smul_mul_assoc,
    mul_smul_comm]

omit [Algebra ℝ A] in
theorem triangle (a : ℕ → ℕ → A) (n : ℕ) :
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

variable [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Base A) (q : A ⊗[ℝ] E) {f g : E → ℝ}

theorem product (n : ℕ) (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    coeff B q (fun x => f x * g x) n =
      ∑ k ∈ Finset.range (n+1), coeff B q f k * coeff B q g (n-k) := by
  induction n generalizing f g with
  | zero => simp [zero]
  | succ n ih =>
    have hh (i : Slots A) :
        coeff B q (diff q i (fun x => f x * g x)) n =
          ∑ k ∈ Finset.range (n+1),
            (coeff B q (diff q i f) k * coeff B q g (n-k) +
             coeff B q f k * coeff B q (diff q i g) (n-k)) := by
      have h₁ := analytic_diff q i hf
      have h₂ := analytic_diff q i hg
      rw [congr B q n (diff_mul q i hf hg),add B q (f := fun x => diff q i f x * g x)
          (g := fun x => f x * diff q i g x) n (h₁.mul hg) (hf.mul h₂),
        ih h₁ hg,ih hf h₂,Finset.sum_add_distrib]
    apply smul_right_injective A (show (n:ℝ)+1 ≠ 0 by positivity)
    dsimp only
    rw [step B q (f := fun x => f x * g x) n (hf.mul hg),merge]
    simp only [hh,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [step B q _ hf,step B q _ hg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Jet

theorem taylor_mul [FiniteDimensional ℝ A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Base A) (q : A ⊗[ℝ] E) {f g : E → ℝ}
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => f x * g x) = taylor B q f * taylor B q g := by
  simp only [Jet.expansion,Jet.product B q _ hf hg]
  rw [Jet.triangle (fun i j => Jet.coeff B q f i * Jet.coeff B q g j),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_subset (Finset.range_mono (Nat.sub_le _ _)) fun j _ hj => ?_
  exact Jet.vanishes B q (by simp only [Finset.mem_range] at hj; omega) f g

end UniqueCFT.Report.Arc
end
