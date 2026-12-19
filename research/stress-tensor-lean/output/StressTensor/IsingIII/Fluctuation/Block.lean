module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! A finite conditional block estimate. Changes in different blocks preserve
one another's likelihood ratios and observable increments. These two consequences
of conditional independence suffice, so there is no need to choose a version
of a conditional law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

variable {Ω I K : Type} [Fintype Ω] [Fintype I] [Fintype K]

/-- A family of finite blocks with reversible changes, uniformly bounded
likelihood ratios and at least one effective change in every block. -/
structure Blocks (w X : Ω → ℝ) (T : I → K → Ω → Ω) (R d : ℝ) : Prop where
  pos : ∀ x, 0 < w x
  mass : ∑ x, w x = 1
  invol : ∀ i k, Function.Involutive (T i k)
  bound : ∀ i k x, w (T i k x) / w x ≤ R
  ratio : ∀ i j, i ≠ j → ∀ k l x,
    w (T i k (T j l x)) / w (T j l x) = w (T i k x) / w x
  diff : ∀ i j, i ≠ j → ∀ k l x,
    X (T j l x) - X (T i k (T j l x)) = X x - X (T i k x)
  gap : ∀ i x, ∃ k, d ≤ |X x - X (T i k x)|

/-- Weighted average in the finite probability space. -/
def avg (w f : Ω → ℝ) : ℝ := ∑ x, w x * f x

theorem avg_mono {w f g : Ω → ℝ} (hw : ∀ x, 0 < w x) (h : ∀ x, f x ≤ g x) :
    avg w f ≤ avg w g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hw x).le

theorem avg_const {w : Ω → ℝ} (hw : ∑ x, w x = 1) (c : ℝ) :
    avg w (fun _ => c) = c := by
  rw [avg, ← Finset.sum_mul, hw, one_mul]

theorem avg_sum (w : Ω → ℝ) (f : I → Ω → ℝ) :
    avg w (fun x => ∑ i, f i x) = ∑ i, avg w (f i) := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_comm

theorem avg_cauchy {w : Ω → ℝ} (hw : ∀ x, 0 < w x) (f g : Ω → ℝ) :
    avg w (fun x => f x * g x) ^ 2 ≤
      avg w (fun x => f x ^ 2) * avg w (fun x => g x ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun x _ => mul_nonneg (hw x).le (sq_nonneg _)
  · exact fun x _ => mul_nonneg (hw x).le (sq_nonneg _)
  · intro x _
    exact le_of_eq (by ring)

namespace Blocks

variable {w X : Ω → ℝ} {T : I → K → Ω → Ω} {R d : ℝ}

private def direction (u v : ℝ) : ℝ := if u ≤ v then -1 else 1

private theorem abs_direction (u v : ℝ) : |direction u v| = 1 := by
  unfold direction
  split <;> simp

private theorem direction_mul {f : ℝ → ℝ} (hf : Monotone f) (u v : ℝ) :
    direction u v * (f u - f v) = |f u - f v| := by
  unfold direction
  split
  next h => rw [abs_of_nonpos (sub_nonpos.mpr (hf h)), neg_one_mul]
  next h => rw [abs_of_nonneg (sub_nonneg.mpr (hf (le_of_not_ge h))), one_mul]

private def term (w X : Ω → ℝ) (A : Ω → Ω) (x : Ω) : ℝ :=
  direction (X x) (X (A x)) - w (A x) / w x * direction (X (A x)) (X x)

/-- A change of variables in the second term transfers a difference to
the test function. No invariance of the probability weights is required. -/
private theorem shift (hw : ∀ x, 0 < w x) {A : Ω → Ω} (hA : Function.Involutive A)
    (g : Ω → ℝ) :
    avg w (fun x => term w X A x * g x) =
      avg w (fun x => direction (X x) (X (A x)) * (g x - g (A x))) := by
  have h (x : Ω) : w x * (term w X A x * g x) =
      w x * (direction (X x) (X (A x)) * g x) -
      w (A x) * (direction (X (A x)) (X (A (A x))) * g (A (A x))) := by
    rw [hA x, term]
    have hp := (hw x).ne'
    field_simp
  let q := fun x => w x * (direction (X x) (X (A x)) * g (A x))
  have he : ∑ x, q (A x) = ∑ x, q x := Equiv.sum_comp (hA.toPerm A) q
  simp only [avg, h, Finset.sum_sub_distrib, mul_sub]
  rw [he]

private def score (w X : Ω → ℝ) (T : I → K → Ω → Ω) (i : I) (x : Ω) : ℝ :=
  ∑ k, term w X (T i k) x

variable (h : Blocks w X T R d)
include h

omit [Fintype I] in
private theorem score_bound (i : I) (x : Ω) :
    |score w X T i x| ≤ Fintype.card K * (1 + R) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : K, (1 + R) := by
      apply Finset.sum_le_sum
      intro k _
      unfold term
      refine (abs_sub _ _).trans ?_
      rw [abs_direction, abs_mul, abs_direction, mul_one,
        abs_of_pos (div_pos (h.pos _) (h.pos _))]
      exact add_le_add_right (h.bound i k x) _
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

omit [Fintype I] in
private theorem score_invariant {i j : I} (hij : i ≠ j) (l : K) (x : Ω) :
    score w X T i (T j l x) = score w X T i x := by
  apply Finset.sum_congr rfl
  intro k _
  have hd := h.diff i j hij k l x
  have h₁ : X (T j l x) ≤ X (T i k (T j l x)) ↔ X x ≤ X (T i k x) := by
    rw [← sub_nonpos, hd, sub_nonpos]
  have h₂ : X (T i k (T j l x)) ≤ X (T j l x) ↔ X (T i k x) ≤ X x := by
    rw [← sub_nonneg, hd, sub_nonneg]
  simp only [term, direction, h₁, h₂, h.ratio i j hij k l x]

omit [Fintype I] in
private theorem score_pairing (i : I) (g : Ω → ℝ) :
    avg w (fun x => score w X T i x * g x) =
      avg w (fun x => ∑ k, direction (X x) (X (T i k x)) * (g x - g (T i k x))) := by
  simp only [score, Finset.sum_mul, avg_sum, shift h.pos (h.invol _ _)]

omit [Fintype I] in
private theorem orthogonal {i j : I} (hij : i ≠ j) :
    avg w (fun x => score w X T i x * score w X T j x) = 0 := by
  rw [h.score_pairing i (score w X T j)]
  simp only [h.score_invariant hij.symm, sub_self, mul_zero, Finset.sum_const_zero,
    avg_const h.mass]

private theorem square :
    avg w (fun x => (∑ i, score w X T i x) ^ 2) ≤
      Fintype.card I * (Fintype.card K * (1 + R)) ^ 2 := by
  classical
  have diag (i : I) :
      (∑ j, avg w (fun x => score w X T j x * score w X T i x)) =
        avg w (fun x => score w X T i x ^ 2) := by
    rw [Finset.sum_eq_single i (fun j _ hj => h.orthogonal hj)
      (fun hi => (hi (Finset.mem_univ i)).elim)]
    simp only [sq]
  simp only [sq (∑ i, score w X T i _), Finset.sum_mul, Finset.mul_sum, avg_sum, diag]
  calc
    _ ≤ ∑ _i : I, (Fintype.card K * (1 + R)) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← avg_const h.mass ((Fintype.card K * (1 + R)) ^ 2)]
      exact avg_mono h.pos fun x => sq_le_sq.mpr ((h.score_bound i x).trans (le_abs_self _))
    _ = _ := by simp

/-- A bounded monotone test detects a gap without assumptions on the
uncontrolled additive part of the observable. -/
theorem estimate (hn : 0 < Fintype.card I) (f : ℝ → ℝ) (hf : Monotone f)
    (g : Ω → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hd : ∀ x y, d ≤ |X x - y| → g x ≤ |f (X x) - f y|) :
    Fintype.card I * avg w g ^ 2 ≤
      (Fintype.card K * (1 + R)) ^ 2 * avg w (fun x => f (X x) ^ 2) := by
  let S (x : Ω) := ∑ i, score w X T i x
  have lower (i : I) : avg w g ≤ avg w (fun x => score w X T i x * f (X x)) := by
    rw [h.score_pairing i (fun x => f (X x))]
    simp only [direction_mul hf]
    apply avg_mono h.pos
    intro x
    obtain ⟨k, hk⟩ := h.gap i x
    exact (hd x _ hk).trans (Finset.single_le_sum
      (f := fun l => |f (X x) - f (X (T i l x))|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have hs : Fintype.card I * avg w g ≤ avg w (fun x => S x * f (X x)) := by
    simp only [S, Finset.sum_mul, avg_sum]
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => lower i)
  have hp : 0 ≤ avg w g := Finset.sum_nonneg fun x _ => mul_nonneg (h.pos x).le (hg x)
  have hq : 0 ≤ avg w (fun x => f (X x) ^ 2) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (h.pos x).le (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < Fintype.card I by exact_mod_cast hn)
  calc
    _ = (Fintype.card I * avg w g) ^ 2 := by ring
    _ ≤ avg w (fun x => S x * f (X x)) ^ 2 := by gcongr
    _ ≤ _ := (avg_cauchy h.pos S (fun x => f (X x))).trans
      ((mul_le_mul_of_nonneg_right h.square hq).trans_eq (mul_assoc _ _ _))

end Blocks

end StressTensor.IsingIII.Fluctuation
end
