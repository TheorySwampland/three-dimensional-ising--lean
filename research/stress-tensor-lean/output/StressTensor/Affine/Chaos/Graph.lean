module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Fourth-moment contraction on the complete graph on four vertices.
A cut through four edges produces a Gram matrix on pairs of edge
indices. Reconnecting the middle two indices permutes the matrix
entries and therefore cannot increase its squared Euclidean norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Chaos

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def twist (t : (I × I) × I × I) : (I × I) × I × I :=
  ((t.1.1,t.2.1),(t.1.2,t.2.2))

theorem twist_bound (F : (I × I) × I × I → ℝ) :
    (∑ t, F t * F (twist t)) ≤ ∑ t, (F t)^2 := by
  let e : ((I × I) × I × I) ≃ ((I × I) × I × I) := ⟨twist, twist, fun _ => rfl, fun _ => rfl⟩
  have he : (∑ t, (F (twist t))^2) = ∑ t, (F t)^2 := e.sum_comp (fun x => F x ^ 2)
  have h : (∑ t, 2 * (F t * F (twist t))) ≤ ∑ t, ((F t)^2 + (F (twist t))^2) :=
    Finset.sum_le_sum fun t _ => by linarith only [sq_nonneg (F t - F (twist t))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, he] at h
  linarith only [h]

def leg (p : Ω → ℝ) (v : Ω → I → ℝ) (i : Ω) (x : I × I) : ℝ :=
  p i * v i x.1 * v i x.2

def summand (p : Ω → ℝ) (G : Ω → Ω → ℝ) (v : Ω → I → ℝ)
    (ij : Ω × Ω) (t : (I × I) × I × I) : ℝ :=
  G ij.1 ij.2 * leg p v ij.1 t.1 * leg p v ij.2 t.2

def cut (p : Ω → ℝ) (G : Ω → Ω → ℝ) (v : Ω → I → ℝ) (t : (I × I) × I × I) : ℝ :=
  ∑ ij, summand p G v ij t

def feature (p : Ω → ℝ) (v : Ω → I → ℝ) (x : I × I) (k : I) : ℝ :=
  ∑ i, leg p v i x * v i k

variable (p : Ω → ℝ) {G : Ω → Ω → ℝ} {v : Ω → I → ℝ}
    (hv : ∀ i j, (∑ a, v i a * v j a) = G i j)

include hv

theorem cut_gram (s t : I × I) :
    cut p G v (s,t) = ∑ k, feature p v s k * feature p v t k := by
  unfold cut feature
  simp_rw [Finset.sum_mul_sum]
  rw [Fintype.sum_prod_type, Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [summand, ← hv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem cut_trace :
    (∑ s, cut p G v (s,s)) = ∑ i, ∑ j, p i * p j * (G i j)^3 := by
  unfold cut
  rw [Finset.sum_comm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  calc
    _ = p i * p j * G i j * ((∑ a, v i a * v j a) * ∑ b, v i b * v j b) := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [Finset.mul_sum, summand, leg]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hv]; ring

theorem cut_bound :
    (∑ t, cut p G v t * cut p G v (twist t)) ≤
      (∑ i, ∑ j, p i * p j * (G i j)^3)^2 := by
  refine (twist_bound _).trans ?_
  rw [Fintype.sum_prod_type, ← cut_trace p hv, sq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [cut_gram p hv, cut_gram p hv, cut_gram p hv]
  simpa only [sq] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (feature p v i) (feature p v j)

end StressTensor.Affine.Chaos
end
