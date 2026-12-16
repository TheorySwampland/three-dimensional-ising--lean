module

public import IsingI.WireBound.Field

/-! Resolving two finite-strength wires into their four possible signs. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open scoped Classical

variable {V : Type*} [Fintype V]

/-- Two free vertices carrying the signs of two fields. Each new edge is
oriented from an ordinary vertex to its auxiliary vertex. -/
def join (J : V → V → ℝ) (h k : V → ℝ) : V ⊕ Bool → V ⊕ Bool → ℝ
  | .inl i, .inl j => J i j
  | .inl i, .inr false => h i
  | .inl i, .inr true => k i
  | .inr _, _ => 0

omit [Fintype V] in
theorem join_nonneg {J : V → V → ℝ} {h k : V → ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hh : 0 ≤ h) (hk : 0 ≤ k) (x y) :
    0 ≤ join J h k x y := by
  rcases x with i | a
  · rcases y with j | (_ | _)
    · exact hJ i j
    · exact hh i
    · exact hk i
  · exact le_rfl

private def spins (a b : Bool) (σ : V → Bool) : V ⊕ Bool → Bool
  | .inl i => σ i
  | .inr false => a
  | .inr true => b

private def splitEquiv : (Bool × Bool × (V → Bool)) ≃ (V ⊕ Bool → Bool) where
  toFun z := spins z.1 z.2.1 z.2.2
  invFun τ := (τ (.inr false), τ (.inr true), fun i => τ (.inl i))
  left_inv _ := rfl
  right_inv τ := by
    funext i
    rcases i with i | (_ | _) <;> rfl

private theorem weight_pos (J : V → V → ℝ) (h k : V → ℝ) (σ : V → Bool) :
    mass (join J h k) 0 (spins true true σ) = mass J (h + k) σ := by
  apply congrArg Real.exp
  simp only [hamiltonian, Fintype.sum_sum_type, Fintype.sum_bool, spins, join,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.add_apply, add_mul,
    Finset.sum_add_distrib, show sgn true = 1 from rfl, mul_one]
  ring

private theorem weight_neg (J : V → V → ℝ) (h k : V → ℝ) (σ : V → Bool) :
    mass (join J h k) 0 (spins true false σ) = mass J (h - k) σ := by
  apply congrArg Real.exp
  simp only [hamiltonian, Fintype.sum_sum_type, Fintype.sum_bool, spins, join,
    Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Pi.sub_apply, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, show sgn true = 1 from rfl,
    show sgn false = -1 from rfl, mul_one, mul_neg, Finset.sum_neg_distrib]
  ring

private theorem split_even (J : V → V → ℝ) (h k : V → ℝ)
    (f : (V ⊕ Bool → Bool) → ℝ) (he : ∀ τ, f (fun x => !(τ x)) = f τ) :
    average (join J h k) 0 f * part (join J h k) 0 =
      2 * ((∑ σ, mass J (h + k) σ * f (spins true true σ)) +
        ∑ σ, mass J (h - k) σ * f (spins true false σ)) := by
  have hflip (b : Bool) :
      (∑ σ, mass (join J h k) 0 (spins false b σ) * f (spins false b σ)) =
        ∑ σ, mass (join J h k) 0 (spins true (!b) σ) * f (spins true (!b) σ) := by
    rw [← flipEquiv.sum_comp]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hspin : spins false b (flipEquiv σ) = fun x => !(spins true (!b) σ x) := by
      funext i
      rcases i with i | (_ | _) <;> simp [spins, flipEquiv]
    rw [hspin, he]
    have hu := mass_flip (join J h k) 0 (spins true (!b) σ)
    rw [neg_zero] at hu
    rw [hu]
  have hs (a b : Bool) (σ : V → Bool) : splitEquiv (a, b, σ) = spins a b σ := rfl
  let : DecidableEq (V ⊕ Bool) := fun a b => Classical.propDecidable (a = b)
  rw [average_mul_part, ← splitEquiv.sum_comp]
  simp only [Fintype.sum_prod_type, hs, Fintype.sum_bool,
    hflip, Bool.not_false, Bool.not_true, weight_pos, weight_neg]
  ring

private theorem part_join (J : V → V → ℝ) (h k : V → ℝ) :
    part (join J h k) 0 = 2 * (part J (h + k) + part J (h - k)) := by
  simpa only [average_const, one_mul, part, mul_one] using split_even J h k (fun _ => 1) (fun _ => rfl)

omit [Fintype V] in
private theorem even_product (a b : V ⊕ Bool) (τ : V ⊕ Bool → Bool) :
    sgn (!(τ a)) * sgn (!(τ b)) = sgn (τ a) * sgn (τ b) := by
  rw [sgn_neg, sgn_neg, neg_mul_neg]

/-- The sign correlation is the normalized difference of the two partition sums. -/
theorem pair_join (J : V → V → ℝ) (h k : V → ℝ) :
    correlation (join J h k) 0 (.inr false) (.inr true) =
      (part J (h + k) - part J (h - k)) / (part J (h + k) + part J (h - k)) := by
  rw [correlation, ← mul_div_cancel_right₀ (average _ _ _) (part_pos (join J h k) 0).ne',
    split_even J h k (fun τ => sgn (τ (.inr false)) * sgn (τ (.inr true))) (even_product _ _), part_join]
  simp only [spins, show sgn true = 1 from rfl, show sgn false = -1 from rfl,
    mul_neg_one, mul_one, Finset.sum_neg_distrib, ← sub_eq_add_neg, part]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem wire_eq (t : ℝ) (T : Finset Site) (o p : Site) (r : ℕ) :
    wire t T o p r = correlation (join (Harnack.coupling (graph T))
      (boxField t T o r) (boxField t T p r)) 0 (.inr false) (.inr true) :=
  (pair_join _ _ _).symm

/-- A correlation between ordinary sites is a positive weighted average
of the two conditional correlations. -/
theorem ordinary_join (J : V → V → ℝ) (h k : V → ℝ) (i j : V) :
    correlation (join J h k) 0 (.inl i) (.inl j) =
      (correlation J (h + k) i j * part J (h + k) +
       correlation J (h - k) i j * part J (h - k)) /
        (part J (h + k) + part J (h - k)) := by
  rw [correlation, ← mul_div_cancel_right₀ (average _ _ _) (part_pos (join J h k) 0).ne',
    split_even J h k (fun τ => sgn (τ (.inl i)) * sgn (τ (.inl j))) (even_product _ _),
    part_join]
  simp only [spins, correlation, average_mul_part]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- The left auxiliary spin is fixed positive in both terms. -/
theorem left_join (J : V → V → ℝ) (h k : V → ℝ) (i : V) :
    correlation (join J h k) 0 (.inr false) (.inl i) =
      (mean J (h + k) i * part J (h + k) +
       mean J (h - k) i * part J (h - k)) /
        (part J (h + k) + part J (h - k)) := by
  rw [correlation, ← mul_div_cancel_right₀ (average _ _ _) (part_pos (join J h k) 0).ne',
    split_even J h k (fun τ => sgn (τ (.inr false)) * sgn (τ (.inl i))) (even_product _ _),
    part_join]
  simp only [spins, show sgn true = 1 from rfl, one_mul, mean, average_mul_part]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

/-- The right auxiliary spin changes sign in the second term. -/
theorem right_join (J : V → V → ℝ) (h k : V → ℝ) (i : V) :
    correlation (join J h k) 0 (.inr true) (.inl i) =
      (mean J (h + k) i * part J (h + k) -
       mean J (h - k) i * part J (h - k)) /
        (part J (h + k) + part J (h - k)) := by
  rw [correlation, ← mul_div_cancel_right₀ (average _ _ _) (part_pos (join J h k) 0).ne',
    split_even J h k (fun τ => sgn (τ (.inr true)) * sgn (τ (.inl i))) (even_product _ _),
    part_join]
  simp only [spins, show sgn true = 1 from rfl, show sgn false = -1 from rfl, neg_one_mul,
    one_mul, mul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, mean, average_mul_part]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

end IsingI.WireBound
end
