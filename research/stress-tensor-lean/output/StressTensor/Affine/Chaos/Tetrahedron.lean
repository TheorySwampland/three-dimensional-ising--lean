module

public import StressTensor.Affine.Chaos.Graph
import Mathlib.Tactic.Ring

/-! Gluing the two copies of the cut gives exactly the six pairings
between four independent signal labels. The weights may have either sign. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Chaos

variable {Ω I : Type*} [Fintype Ω] [Fintype I]

def tetra (p : Ω → ℝ) (G : Ω → Ω → ℝ) (ij kl : Ω × Ω) : ℝ :=
  (p ij.1 * p ij.2 * G ij.1 ij.2) * (p kl.1 * p kl.2 * G kl.1 kl.2) *
    ((G ij.1 kl.1 * G ij.1 kl.2) * (G ij.2 kl.1 * G ij.2 kl.2))

variable (p : Ω → ℝ) {G : Ω → Ω → ℝ} {v : Ω → I → ℝ}
    (hv : ∀ i j, (∑ a, v i a * v j a) = G i j)

include hv

omit [Fintype Ω] in
theorem glue (ij kl : Ω × Ω) :
    (∑ t, summand p G v ij t * summand p G v kl (twist t)) = tetra p G ij kl := by
  let M := (p ij.1 * p ij.2 * G ij.1 ij.2) * (p kl.1 * p kl.2 * G kl.1 kl.2)
  calc
    _ = M * (((∑ d, v ij.2 d * v kl.2 d) * ∑ c, v ij.2 c * v kl.1 c) *
        ((∑ b, v ij.1 b * v kl.2 b) * ∑ a, v ij.1 a * v kl.1 a)) := by
      simp only [Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [summand, twist, leg, M]
      ring
    _ = _ := by simp only [hv, M, tetra]; ring

theorem tetra_bound :
    (∑ ij, ∑ kl, tetra p G ij kl) ≤ (∑ i, ∑ j, p i * p j * (G i j)^3)^2 := by
  refine Eq.trans_le ?_ (cut_bound p hv)
  unfold cut
  simp_rw [Finset.sum_mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun kl _ => glue p hv ij kl

end StressTensor.Affine.Chaos
end
