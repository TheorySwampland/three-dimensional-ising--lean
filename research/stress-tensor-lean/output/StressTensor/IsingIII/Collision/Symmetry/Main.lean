module

public import StressTensor.IsingIII.Collision.Symmetry.Permutation

/-! Each possible midpoint slot gives the same complex contraction.
Numbering that slot last identifies it with the principal term. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Symmetry

open Filter
open scoped ContDiff Topology
open EvenOrder (jet)

variable {f : Space → ℝ} {x : Space}

private def term {m : ℕ} (f : Space → ℝ) (x : Space) (s : Fin m) (I : Fin m → Fin 3) : ℂ :=
  (∏ i, null (I i)) * (iteratedFDeriv ℝ m f x
    (Function.update (fun i => axis 1 (I i)) s (axis 0 (I s))) : ℂ)

private theorem term_permute (hf : ContDiffAt ℝ ∞ f x) {m : ℕ}
    (σ : Equiv.Perm (Fin m)) (s : Fin m) (I : Fin m → Fin 3) :
    term f x s (I ∘ σ) = term f x (σ s) I := by
  unfold term
  have hp : (∏ i, null ((I ∘ σ) i)) = ∏ i, null (I i) :=
    Equiv.prod_comp σ (fun i => null (I i))
  rw [hp, ← permute hf σ (Function.update (fun i => axis 1 (I i)) (σ s) (axis 0 (I (σ s)))),
    Function.update_comp_eq_of_injective _ σ.injective]
  rfl

private theorem slot_sum (hf : ContDiffAt ℝ ∞ f x) {m : ℕ} (s t : Fin m) :
    ∑ I, term f x s I = ∑ I, term f x t I := by
  let σ := Equiv.swap s t
  rw [← Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl (Fin 3))) (term f x s)]
  refine Finset.sum_congr rfl fun I _ => ?_
  change term f x s (I ∘ σ) = term f x t I
  rw [term_permute hf, show σ s = t from Equiv.swap_apply_left _ _]

private theorem last_sum (n : ℕ) (hf : ContDiffAt ℝ ∞ f x) :
    ∑ I, term f x (Fin.last n) I = principal n f x := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 3)), Fintype.sum_prod_type]
  unfold principal jet
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold term
  rw [last_slot hf, Fin.prod_univ_castSucc]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, Fin.init_def,
    Function.update_self, Function.update_of_ne (Fin.castSucc_ne_last _)]
  ac_rfl

/-- The leading coefficient is the sum of n+1 equal contributions,
including the order-one case with no relative derivatives. -/
theorem leading_eq (n : ℕ) {f : Space → ℝ} {x : Space} (hf : ContDiffAt ℝ ∞ f x) :
    leading (n + 1) f x = ((n : ℂ) + 1) * principal n f x := by
  simp only [leading, Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ s : Fin (n + 1), ∑ I, term f x s I) = _
  have he (s : Fin (n + 1)) : ∑ I, term f x s I = principal n f x :=
    (slot_sum hf s (Fin.last n)).trans (last_sum n hf)
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]

end StressTensor.IsingIII.Collision.Symmetry
end
