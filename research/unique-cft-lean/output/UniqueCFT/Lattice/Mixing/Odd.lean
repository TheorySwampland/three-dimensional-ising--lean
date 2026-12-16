module

public import UniqueCFT.Lattice.Mixing.Flip
import Mathlib.Tactic.Ring

/-!
# One or two odd spin channels

Inside a fixed sector, one independent spin field is integrated first.
Oddness in the second field gives a uniform bound on this inner integral.
When the first field is odd as well, the same cancellation applies again.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open Graph

variable {V E E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']

/-- Both arguments are observed only on `U`. -/
def PairLocal (U : Finset V) (F : (V → Bool) → (V → Bool) → ℝ) : Prop :=
  ∀ σ τ σ' τ', (∀ v ∈ U, σ v = σ' v) → (∀ v ∈ U, τ v = τ' v) →
    F σ τ = F σ' τ'

omit [DecidableEq E] in
private lemma reverse_away (g : Graph V E) (U W : Finset V) (B : Finset E)
    (h : ¬fkConnects g U W B) (σ : V → Bool) :
    ∀ v ∈ W, reverseSpin (g.reached B U) σ v = σ v := by
  have hd := not_not.mp (mt (fkConnects_iff g U W B).mpr h)
  intro v hv
  exact ite_eq_right (Finset.disjoint_right.mp hd hv)

omit [DecidableEq E] in
private lemma reverse_near (g : Graph V E) (U : Finset V) (B : Finset E) (σ : V → Bool) :
    ∀ v ∈ U, reverseSpin (g.reached B U) σ v = (!σ v) :=
  fun _ hv => ite_eq_left (g.subset_reached B U hv)

private lemma inner_bound (h : Graph V E') (T U W : Finset V)
    (F H : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ σ τ, |F σ τ| ≤ 1) (hH : ∀ σ τ, |H σ τ| ≤ 1)
    (lF : PairLocal U F) (lH : PairLocal W H)
    (oF' : ∀ σ τ, F σ (fun v => !τ v) = -F σ τ) (σ : V → Bool) :
    |spinAvg (fun τ => h.fieldWeight T 0 1 0 τ * (F σ τ * H σ τ))| ≤
      h.Z T 0 * fkConnection h T U W := by
  rw [← mul_one (h.Z T 0 * fkConnection h T U W)]
  apply fk_flip_bound h T U W (fun τ => F σ τ * H σ τ)
  · intro τ
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hH σ τ)).trans (hF σ τ)
  · intro B hb τ
    rw [lF _ _ σ (fun v => !τ v) (fun _ _ => rfl) (reverse_near h U B τ),
      lH _ _ σ τ (fun _ _ => rfl) (reverse_away h U W B hb τ), oF', neg_mul]

omit [DecidableEq E] [DecidableEq E'] in
private lemma inner_odd (g : Graph V E) (h : Graph V E') (T U W : Finset V)
    (F H : (V → Bool) → (V → Bool) → ℝ)
    (lF : PairLocal U F) (lH : PairLocal W H)
    (oF : ∀ σ τ, F (fun v => !σ v) τ = -F σ τ)
    (B : Finset E) (hb : ¬fkConnects g U W B) (σ : V → Bool) :
    spinAvg (fun τ => h.fieldWeight T 0 1 0 τ *
      (F (reverseSpin (g.reached B U) σ) τ * H (reverseSpin (g.reached B U) σ) τ)) =
      -spinAvg (fun τ => h.fieldWeight T 0 1 0 τ * (F σ τ * H σ τ)) := by
  rw [spinAvg, spinAvg, ← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [lF _ _ (fun v => !σ v) τ (reverse_near g U B σ) (fun _ _ => rfl),
    lH _ _ σ τ (reverse_away g U W B hb σ) (fun _ _ => rfl), oF, neg_mul, mul_neg]

variable (g : Graph V E) (h : Graph V E') (S T U W : Finset V)
  (F H : (V → Bool) → (V → Bool) → ℝ)

/-- If the inner observable is odd in the second type, a connection in the
second type is necessary, independently of its first-type dependence. -/
theorem fk_odd_right
    (hF : ∀ σ τ, |F σ τ| ≤ 1) (hH : ∀ σ τ, |H σ τ| ≤ 1)
    (lF : PairLocal U F) (lH : PairLocal W H)
    (oF' : ∀ σ τ, F σ (fun v => !τ v) = -F σ τ) :
    |spinAvg (fun σ => spinAvg (fun τ =>
      g.fieldWeight S 0 1 0 σ * h.fieldWeight T 0 1 0 τ * (F σ τ * H σ τ)))| ≤
      g.Z S 0 * h.Z T 0 * fkConnection h T U W := by
  simp_rw [mul_assoc (g.fieldWeight S 0 1 0 _), spinAvg_mul_left]
  rw [mul_assoc]
  exact spinAvg_weight_abs_le g S _ (inner_bound h T U W F H hF hH lF lH oF')

/-- Oddness in both types forces two connections. The graphs need not have
the same edge set, and their domains may be chosen independently. -/
theorem fk_odd_pair
    (hF : ∀ σ τ, |F σ τ| ≤ 1) (hH : ∀ σ τ, |H σ τ| ≤ 1)
    (lF : PairLocal U F) (lH : PairLocal W H)
    (oF : ∀ σ τ, F (fun v => !σ v) τ = -F σ τ)
    (oF' : ∀ σ τ, F σ (fun v => !τ v) = -F σ τ) :
    |spinAvg (fun σ => spinAvg (fun τ =>
      g.fieldWeight S 0 1 0 σ * h.fieldWeight T 0 1 0 τ * (F σ τ * H σ τ)))| ≤
      g.Z S 0 * h.Z T 0 * (fkConnection g S U W * fkConnection h T U W) := by
  simp_rw [mul_assoc (g.fieldWeight S 0 1 0 _), spinAvg_mul_left]
  rw [mul_mul_mul_comm (g.Z S 0)]
  exact fk_flip_bound g S U W _ (inner_bound h T U W F H hF hH lF lH oF')
    (inner_odd g h T U W F H lF lH oF)

end UniqueCFT.Mixing

end
