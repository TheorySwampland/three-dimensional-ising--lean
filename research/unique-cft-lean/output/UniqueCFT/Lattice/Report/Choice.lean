module

public import UniqueCFT.Lattice.Report.Repair
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-! One fixed repair for every sufficiently late realization of the
finite tables. The microscopic response itself need not converge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter
open scoped Topology Classical

variable {A : Type*} [Fintype A]

/-- Normalize the limiting probabilities on the retained outputs. -/
def Law.restrict (p : Law A) (G : Finset A) (hg : G.Nonempty) : Law ↥G where
  mass b := p.mass b.val / p.weight G
  positive _ := div_pos (p.positive _) (p.weight_pos hg)
  total := by
    rw [← Finset.sum_div, Finset.sum_coe_sort G p.mass]
    exact div_self (p.weight_pos hg).ne'

/-- A common selection and resampling rule, including a fresh coin of
probability ρ/4. The bound on contamination is only required on late
tables, while the positive floor holds on every input. -/
theorem exists_repair {D : Type*} {l : Filter D} {p : Law A} {e : A → ℝ}
    {P : D → Law A} {E : D → A → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ < 1)
    (hn : ∀ a, 0 ≤ e a) (he : ∑ a, e a ≤ ρ ^ 3 / 2)
    (hp : ∀ a, Tendsto (fun n => (P n).mass a) l (𝓝 (p.mass a)))
    (hE : ∀ a, Tendsto (fun n => E n a) l (𝓝 (e a))) :
    ∃ r : Repair A, r.keep = good p e ρ ∧
      (∃ m > 0, ∀ (q : Law A) (b : ↥r.keep), m ≤ (r.apply q).mass b) ∧
      ∀ᶠ n in l, r.Accepts (P n) ρ ∧ ∀ b ∈ r.keep, E n b ≤ 2 * ρ ^ 2 * (P n).mass b := by
  let G := good p e ρ
  have hg := good_nonempty p hρ hsmall hn he
  let r : Repair A := ⟨G, p.restrict G hg, ρ / 4, by linarith, by linarith⟩
  refine ⟨r, rfl, r.uniform_floor, (r.eventually_accepts hp ?_).and (eventually_good hρ hp hE)⟩
  intro b
  have hmass : p.mass b.val = p.weight G * r.coin.mass b :=
    (mul_div_cancel₀ _ (p.weight_pos hg).ne').symm
  have hlim : (r.apply p).mass b = r.coin.mass b := by
    change (1 - r.fresh) * p.mass b.val +
      (1 - (1 - r.fresh) * p.weight G) * r.coin.mass b = _
    rw [hmass]
    ring
  rw [hlim, hmass, ← mul_assoc]
  apply mul_lt_mul_of_pos_right _ (r.coin.positive b)
  change 1 - ρ < (1 - ρ / 4) * p.weight G
  have hw : 1 - ρ / 2 ≤ p.weight G := good_weight p hρ hn he
  exact (show 1 - ρ < (1 - ρ / 4) * (1 - ρ / 2) by
    linarith only [hρ, sq_nonneg ρ]).trans_le
      (mul_le_mul_of_nonneg_left hw (by linarith only [hsmall]))

variable {X Y B U V : Type*} [Fintype X] [Fintype Y] [Fintype B] [Fintype U] [Fintype V]

/-- From computable row bounds and two approximate conditional
decompositions to a uniformly good output, label by label. -/
theorem Repair.loss_le (r : Repair A) (p : Law X) (q : Law Y)
    (T : X → Law A) (S : Y → Law B) (T' : X → Law U) (S' : Y → Law V)
    (W : X × Y → ℝ) (K : A × B → ℝ) (K' : U × V → ℝ)
    (M : U → Y → ℝ) (J : X → U → Y → ℝ) (L : Y → V → U → ℝ)
    (hJ : ∀ x y, ∑ u, J x u y = weighted p q W x y)
    (hL : ∀ y u, ∑ v, L y v u = M u y) (hW : StochasticRows q W)
    {ρ δ : ℝ} (hρ : 0 < ρ) (ha : r.Accepts (p.bind T) ρ)
    (hrow : ∀ b ∈ r.keep, row (p.joint T T') (q.joint S S') K K' b ≤
      2 * ρ ^ 2 * (p.bind T).mass b)
    (hdef : defect J (p.posterior T') M +
      defect L (q.posterior S') (fun v u => weighted (p.bind T') (q.bind S') K' u v) ≤ δ)
    (hδ : ∀ b ∈ r.keep, δ ≤ ρ * (p.bind T).mass b / 4) (b : ↥r.keep) :
    loss p q (fun x => r.apply (T x)) W b ≤ 8 * ρ := by
  have hrec := (reconstruction_bound p q T' S' W K' M J L hJ hL).trans hdef
  have hraw := Report.loss_bound p q T S T' S' K K' W hrec b.val
  have hgood := retained_loss ((p.bind T).positive b.val) hρ (hδ b.val b.property)
    (hrow b.val b.property) hraw
  exact (r.loss_bound p q T hW hρ.le ha b).trans (by linarith only [hgood])

/-- An additional small change of the effective report kernel preserves
all the per-label estimates. The original marginal lower bound suffices. -/
theorem StochasticRows.perturbed_loss {q : Law Y} {W : X × Y → ℝ} (h : StochasticRows q W)
    (p : Law X) (T S : X → Law A) {δ m : ℝ} (hm : 0 < m)
    (hbound : p.mean (fun x => (T x).distance (S x)) ≤ δ)
    (a : A) (ha : m ≤ (p.bind T).mass a) :
    loss p q S W a ≤ loss p q T W a + 4 * δ / m := by
  have ht : p.mean (fun x => |(T x).mass a - (S x).mass a|) ≤ δ :=
    (p.mean_mono fun x => Finset.single_le_sum
      (f := fun b => |(T x).mass b - (S x).mass b|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ a)).trans hbound
  have hd : 0 ≤ (p.posterior T a).distance (p.posterior S a) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (h.loss_change p T S a a).trans (add_le_add_right ?_ _)
  rw [le_div_iff₀ hm]
  linarith only [ht, p.posterior_distance T S a, mul_le_mul_of_nonneg_right ha hd]

end UniqueCFT.Report
end
