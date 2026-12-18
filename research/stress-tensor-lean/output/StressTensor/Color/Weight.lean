module

public import StressTensor.Cone.Test
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! In the independent-copy limit, every Wick pairing cancels after
the color projection. Each monochromatic four-leg term has coefficient
−1/256, giving −1/64 after summing over the four copies. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open StressTensor.Cone StressTensor.Separation

abbrev Assignment := Fin 4 → Fin 4

def coeff (c : Assignment) : ℝ := ∏ i, weight i (c i)

def same (c : Assignment) : Prop := ∀ i, c i = c 0

instance (c : Assignment) : Decidable (same c) := by unfold same; infer_instance

theorem coeff_constant (g : Fin 4) : coeff (fun _ => g) = -(1/256) := by
  fin_cases g <;> norm_num [coeff, weight, Fin.prod_univ_succ]

theorem weight_zero (g : Fin 4) : weight 0 g = 1/4 := by
  fin_cases g <;> rfl

private theorem flip_exists (i : Fin 4) (hi : i ≠ 0) :
    ∃ e : Equiv.Perm (Fin 4), ∀ g, weight i (e g) = -weight i g := by
  fin_cases i
  · exact False.elim (hi rfl)
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_⟩
    intro g
    fin_cases g <;> norm_num [weight, Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, ?_⟩
    intro g
    fin_cases g <;> norm_num [weight, Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_⟩
    intro g
    fin_cases g <;> norm_num [weight, Equiv.swap_apply_def]

private def switch (i : Fin 4) (e : Equiv.Perm (Fin 4)) : Equiv.Perm Assignment :=
  Equiv.piCongrRight fun d => if d = 0 ∨ d = i then e else Equiv.refl _

private theorem switch_apply (i : Fin 4) (e : Equiv.Perm (Fin 4)) (c : Assignment) (d : Fin 4) :
    switch i e c d = if d = 0 ∨ d = i then e (c d) else c d := by
  unfold switch
  by_cases hd : d = 0 ∨ d = i <;> simp [hd]

private theorem coeff_switch (i : Fin 4) (e : Equiv.Perm (Fin 4))
    (he : ∀ g, weight i (e g) = -weight i g) (c : Assignment) :
    coeff (switch i e c) = -coeff c := by
  have hprod : (∏ d ∈ Finset.univ.erase i, weight d (switch i e c d)) =
      ∏ d ∈ Finset.univ.erase i, weight d (c d) := by
    refine Finset.prod_congr rfl fun d hd => ?_
    by_cases h : d = 0
    · simp only [h, weight_zero]
    rw [switch_apply, ite_eq_right (not_or.mpr ⟨h, (Finset.mem_erase.mp hd).1⟩)]
  unfold coeff
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun d => weight d (c d)) (Finset.mem_univ i),
    hprod, switch_apply, ite_eq_left (Or.inr rfl), he, neg_mul]

/-- In every pairing one factor contains color zero. Switching the two
labels of that factor reverses the sign and preserves its equality test. -/
theorem pairing_zero (i j k : Fin 4) (hi : i ≠ 0)
    (hj : j ≠ 0) (hji : j ≠ i) (hk : k ≠ 0) (hki : k ≠ i) (A B : ℝ) :
    (∑ c : Assignment, coeff c *
      ((if c 0 = c i then A else 0) * (if c j = c k then B else 0))) = 0 := by
  obtain ⟨e, he⟩ := flip_exists i hi
  let F (c : Assignment) := coeff c *
    ((if c 0 = c i then A else 0) * (if c j = c k then B else 0))
  have h (c : Assignment) : F (switch i e c) = -F c := by
    simp only [F, coeff_switch i e he, switch_apply, true_or, or_true, ite_true,
      hj, hk, hji, hki, or_self, ite_false, EmbeddingLike.apply_eq_iff_eq, neg_mul]
  have hs := Equiv.sum_comp (switch i e) F
  simp only [h, Finset.sum_neg_distrib] at hs
  exact neg_eq_self.mp hs

theorem same_sum (D : ℝ) :
    (∑ c : Assignment, coeff c * (if same c then D else 0)) = -(D / 64) := by
  let e (g : Fin 4) : Assignment := fun _ => g
  have hi : Function.Injective e := fun _ _ h => congrFun h 0
  have he (c : Assignment) (_ : c ∈ Finset.univ) (hc : c ∉ Finset.univ.image e) :
      coeff c * (if same c then D else 0) = 0 := by
    have hn : ¬ same c := fun h =>
      hc (Finset.mem_image.mpr ⟨c 0, Finset.mem_univ _, funext fun i => (h i).symm⟩)
    rw [ite_eq_right hn, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) he,
    Finset.sum_image hi.injOn]
  simp only [e, coeff_constant, same, implies_true, ite_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

end StressTensor.Color
end
