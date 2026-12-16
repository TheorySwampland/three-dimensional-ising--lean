module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Positive factors from vanishing exchange minors

Two complete records sharing the same left label admit an exchange of
the left endpoint, and similarly on the right. These identities choose
one positive unit vector per label rather than per complete record.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

variable {I A B U V : Type*} [Fintype U] [Fintype V]

/-- Normalized endpoint vectors, shared by all records with a common
label on the corresponding side. -/
structure ShellFactors (l : I → A) (r : I → B) (H : I → U → V → ℝ) where
  left : A → U → ℝ
  right : B → V → ℝ
  coeff : I → ℝ
  left_pos : ∀ a u, 0 < left a u
  right_pos : ∀ b v, 0 < right b v
  coeff_pos : ∀ i, 0 < coeff i
  left_unit : ∀ a, ∑ u, left a u ^ 2 = 1
  right_unit : ∀ b, ∑ v, right b v ^ 2 = 1
  factor : ∀ i u v, H i u v = coeff i * (left (l i) u * right (r i) v)

private theorem unit_normalize [Nonempty U] (x : U → ℝ) (hx : ∀ u, 0 < x u) :
    ∃ (a : U → ℝ) (c : ℝ), (∀ u, 0 < a u) ∧ (∑ u, a u ^ 2) = 1 ∧ ∀ u, a u = x u / c := by
  have hp : 0 < ∑ u, x u ^ 2 :=
    Finset.sum_pos (fun i _ => sq_pos_of_pos (hx i)) Finset.univ_nonempty
  let c := Real.sqrt (∑ u, x u ^ 2)
  refine ⟨fun u => x u / c, c, fun u => div_pos (hx u) (Real.sqrt_pos.mpr hp), ?_, fun u => rfl⟩
  simp only [div_pow, c, Real.sq_sqrt hp.le]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, mul_inv_cancel₀ hp.ne']

omit [Fintype U] [Fintype V] in
private theorem representatives [Nonempty I] (l : I → A) :
    ∃ s : A → I, ∀ i, l (s (l i)) = l i := by
  classical
  let s (a : A) := if ha : ∃ i, l i = a then Classical.choose ha else Classical.arbitrary I
  refine ⟨s, fun i => ?_⟩
  have h : ∃ j, l j = l i := ⟨i, rfl⟩
  rw [show s (l i) = Classical.choose h from dite_eq_left h]
  exact Classical.choose_spec h

theorem exists_shellFactors [Nonempty I] [Nonempty U] [Nonempty V]
    (l : I → A) (r : I → B) (H : I → U → V → ℝ) (hp : ∀ i u v, 0 < H i u v)
    (hl : ∀ i j, l i = l j → ∀ u u' v v',
      H i u v * H j u' v' = H i u' v * H j u v')
    (hr : ∀ i j, r i = r j → ∀ u u' v v',
      H i u v * H j u' v' = H i u v' * H j u' v) :
    Nonempty (ShellFactors l r H) := by
  classical
  let x := Classical.arbitrary U
  let y := Classical.arbitrary V
  obtain ⟨s, hs⟩ := representatives l
  obtain ⟨t, ht⟩ := representatives r
  choose a c ha ha₁ ha₂ using fun i : A => unit_normalize (fun u => H (s i) u y)
    (fun u => hp _ u _)
  choose b d hb hb₁ hb₂ using fun j : B => unit_normalize (fun v => H (t j) x v)
    (fun v => hp _ _ v)
  let q (i : I) := H i x y / (a (l i) x * b (r i) y)
  refine ⟨⟨a, b, q, ha, hb, fun i => div_pos (hp i _ _) (mul_pos (ha _ _) (hb _ _)),
    ha₁, hb₁, ?_⟩⟩
  intro i u v
  have hu : H i u v * a (l i) x = H i x v * a (l i) u := by
    rw [ha₂, ha₂, ← mul_div_assoc, ← mul_div_assoc]
    exact congrArg (fun z => z / c (l i)) (hl i _ (hs i).symm u x v y)
  have hv : H i x v * b (r i) y = H i x y * b (r i) v := by
    rw [hb₂, hb₂, ← mul_div_assoc, ← mul_div_assoc]
    exact congrArg (fun z => z / d (r i)) (hr i _ (ht i).symm x x v y)
  unfold q
  rw [div_mul_eq_mul_div, eq_div_iff (mul_pos (ha _ _) (hb _ _)).ne',
    ← mul_assoc, hu, mul_right_comm, hv]
  ring

theorem ShellFactors.norm_sq {l : I → A} {r : I → B} {H : I → U → V → ℝ}
    (F : ShellFactors l r H) (i : I) :
    ∑ u, ∑ v, H i u v ^ 2 = F.coeff i ^ 2 := by
  simp only [F.factor, mul_pow, ← Finset.mul_sum, F.right_unit, mul_one, F.left_unit]

end UniqueCFT.Entropy.Mutual
end
