module

public import UniqueCFT.Lattice.Report.Row
import Mathlib.Tactic.Linarith

/-! Passing from the finite squared increment to the microscopic
within-letter error. This bound does not assume convergence of the
conditional microscopic laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

variable {X Y A B U V : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype U] [Fintype V]

/-- The conditional mean as a center costs at most twice the error
relative to an arbitrary candidate center. -/
theorem Law.deviation_le (p : Law X) (f : X → ℝ) (c : ℝ) :
    p.mean (fun x => |f x - p.mean f|) ≤ 2 * p.mean (fun x => |f x - c|) := by
  have h := p.abs_mean_le (fun x => f x - c)
  rw [p.mean_sub, p.mean_const, abs_sub_comm (p.mean f)] at h
  have h' := p.mean_mono (fun x => abs_sub_le (f x) c (p.mean f))
  rw [p.mean_add, p.mean_const] at h'
  linarith only [h, h']

/-- The mean deviation of microscopic density rows after observing
a fixed old label on the first side. -/
def loss (p : Law X) (q : Law Y) (T : X → Law A) (W : X × Y → ℝ) (a : A) : ℝ :=
  q.mean fun y => (p.posterior T a).mean
    (fun x => |W (x, y) - (p.posterior T a).mean (fun x' => W (x', y))|)

theorem loss_le (p : Law X) (q : Law Y) (T : X → Law A) (W : X × Y → ℝ) (a : A)
    (g : Y → ℝ) :
    loss p q T W a ≤ 2 * ((p.posterior T a).pair q).mean (fun z => |W z - g z.2|) := by
  rw [loss, Law.pair_mean, Law.mean_comm (p.posterior T a) q, ← Law.mean_const_mul]
  exact q.mean_mono fun y => (p.posterior T a).deviation_le (fun x => W (x, y)) (g y)

/-- Multiplying by the observed label mass avoids any inverse
small-probability factor in the transfer of the microscopic error. -/
theorem posterior_cost (p : Law X) (q : Law Y) (T : X → Law A)
    {d : X × Y → ℝ} (hd : ∀ z, 0 ≤ d z) (a : A) :
    (p.bind T).mass a * ((p.posterior T a).pair q).mean d ≤ (p.pair q).mean d := by
  rw [Law.pair_mean, p.posterior_mean, Law.pair_mean]
  exact p.mean_mono fun x =>
    mul_le_of_le_one_left (q.mean_nonneg fun y => hd (x, y)) ((T x).le_one a)

variable (p : Law X) (q : Law Y) (T : X → Law A) (S : Y → Law B)
  (T' : X → Law U) (S' : Y → Law V) (K : A × B → ℝ) (K' : U × V → ℝ)

omit [Fintype X] [Fintype Y] [Fintype A] in
theorem row_mean_square (a : A) (z : X × Y) :
    |(separate T' S' z).mean K' - (S z.2).mean (fun b => K (a, b))| ^ 2 ≤
      rowSquare S T' S' K K' a z := by
  have h := ((S z.2).pair (separate T' S' z)).square_mean_le
    (fun w => K' w.2 - K (a, w.1))
  rw [Law.mean_sub, Law.pair_right, Law.pair_left _ _ (fun b => K (a, b))] at h
  rw [sq_abs]
  exact h

/-- The per-label Cauchy bound expressed in terms of the finite row. -/
theorem row_root (a : A) :
    (p.bind T).mass a * ((p.posterior T a).pair q).mean
      (fun z => |(separate T' S' z).mean K' - (S z.2).mean (fun b => K (a, b))|) ≤
      Real.sqrt ((p.bind T).mass a * row (p.joint T T') (q.joint S S') K K' a) := by
  apply Real.le_sqrt_of_sq_le
  rw [row_eq, mul_pow, ← mul_assoc, pow_two ((p.bind T).mass a)]
  apply mul_le_mul_of_nonneg_left _ (mul_self_nonneg _)
  exact (Law.square_mean_le _ _).trans (Law.mean_mono _ (row_mean_square S T' S' K K' a))

/-- The old pair density K can be any proxy for this inequality.
Only the microscopic approximation by the newer density is required. -/
theorem loss_bound (W : X × Y → ℝ) {δ : ℝ}
    (hδ : (p.pair q).mean (fun z => |W z - (separate T' S' z).mean K'|) ≤ δ)
    (a : A) :
    (p.bind T).mass a * loss p q T W a ≤
      2 * δ + 2 * Real.sqrt ((p.bind T).mass a * row (p.joint T T') (q.joint S S') K K' a) := by
  let g := fun y => (S y).mean (fun b => K (a, b))
  let R := (p.posterior T a).pair q
  have ht := R.mean_mono fun z => abs_sub_le (W z) ((separate T' S' z).mean K') (g z.2)
  rw [Law.mean_add] at ht
  have h₁ := (posterior_cost p q T (d := fun z => |W z - (separate T' S' z).mean K'|)
    (fun _ => abs_nonneg _) a).trans hδ
  have h₂ := row_root p q T S T' S' K K' a
  have hpos := ((p.bind T).positive a).le
  have h₃ := mul_le_mul_of_nonneg_left (loss_le p q T W a g) hpos
  have h₄ := mul_le_mul_of_nonneg_left ht hpos
  dsimp only [g, R] at h₃ h₄
  linarith only [h₁, h₂, h₃, h₄]

/-- The total cost is bounded by the increment in the squared density
norm and the microscopic approximation error. -/
theorem sum_row_le (W : X × Y → ℝ) {C δ : ℝ}
    (hK : K = (p.pair q).prediction (separate T S) W)
    (hC : 0 ≤ C) (hbound : ∀ a, |K a| ≤ C)
    (hδ : (p.pair q).mean (fun z => |W z - (separate T' S' z).mean K'|) ≤ δ) :
    ∑ a, row (p.joint T T') (q.joint S S') K K' a ≤
      ((p.bind T').pair (q.bind S')).energy K' - ((p.bind T).pair (q.bind S)).energy K +
        2 * C * δ := by
  rw [sum_row, ← p.pair_bind q T' S', ← p.pair_bind q T S]
  subst K
  exact Law.increment_le _ _ _ _ _ hC hbound hδ

end UniqueCFT.Report
end
