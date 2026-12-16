module

public import UniqueCFT.Lattice.Report.Select
public import UniqueCFT.Lattice.Report.Perturb
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Remove bad labels by resampling with fixed private probabilities.
The same formula includes a small fresh-coin probability on every
input. This gives a uniform output floor and keeps the posterior
close to the original posterior of each retained label. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter
open scoped Topology Classical

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Fintype A]

/-- The resampling weights and the fresh-coin probability are chosen
once, independently of the actual hidden record and scale. -/
structure Repair (A : Type*) where
  keep : Finset A
  coin : Law ↥keep
  fresh : ℝ
  positive : 0 < fresh
  small : fresh < 1

namespace Repair

variable (r : Repair A)

theorem residual_lower (p : Law A) :
    r.fresh ≤ 1 - (1 - r.fresh) * p.weight r.keep := by
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr r.small.le) (p.weight_le r.keep)]

/-- Keep the old label unless it is bad or the fresh coin fires. -/
def apply (p : Law A) : Law ↥r.keep where
  mass b := (1 - r.fresh) * p.mass b.val +
    (1 - (1 - r.fresh) * p.weight r.keep) * r.coin.mass b
  positive b := add_pos (mul_pos (sub_pos.mpr r.small) (p.positive _))
    (mul_pos (r.positive.trans_le (r.residual_lower p)) (r.coin.positive b))
  total := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_coe_sort r.keep p.mass, r.coin.total]
    unfold Law.weight
    ring

theorem floor (p : Law A) (b : ↥r.keep) :
    r.fresh * r.coin.mass b ≤ (r.apply p).mass b :=
  (mul_le_mul_of_nonneg_right (r.residual_lower p) (r.coin.positive b).le).trans
    (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr r.small.le) (p.positive _).le))

theorem uniform_floor :
    ∃ m > 0, ∀ (p : Law A) (b : ↥r.keep), m ≤ (r.apply p).mass b := by
  have := r.coin.nonempty
  obtain ⟨b, _, hb⟩ := Finset.exists_min_image Finset.univ r.coin.mass Finset.univ_nonempty
  exact ⟨_, mul_pos r.positive (r.coin.positive b), fun p a =>
    (mul_le_mul_of_nonneg_left (hb a (Finset.mem_univ _)) r.positive.le).trans (r.floor p a)⟩

theorem bind (p : Law X) (T : X → Law A) :
    p.bind (fun x => r.apply (T x)) = r.apply (p.bind T) := by
  have hw : p.mean (fun x => (T x).weight r.keep) = (p.bind T).weight r.keep := by
    simp only [Law.weight, Law.bind_mass]
    exact p.mean_sum r.keep (fun b x => (T x).mass b)
  ext b
  simp only [Law.bind_mass, apply, Law.mean_add, Law.mean_const_mul, Law.mean_mul_const,
    Law.mean_sub, Law.mean_const, hw]

/-- Bound the fraction of each posterior that was supplied by resampling. -/
def Accepts (p : Law A) (ρ : ℝ) : Prop :=
  ∀ b : ↥r.keep, (1 - ρ) * (r.apply p).mass b ≤ (1 - r.fresh) * p.mass b.val

theorem posterior_domination (p : Law X) (T : X → Law A) {ρ : ℝ}
    (h : r.Accepts (p.bind T) ρ) (b : ↥r.keep) (x : X) :
    (1 - ρ) * (p.posterior T b.val).mass x ≤
      (p.posterior (fun z => r.apply (T z)) b).mass x := by
  rw [Law.posterior_mass, Law.posterior_mass, r.bind, ← mul_div_assoc]
  rw [div_le_div_iff₀ ((p.bind T).positive _) ((r.apply (p.bind T)).positive _)]
  have h₁ := mul_le_mul_of_nonneg_left (h b) (mul_pos (p.positive x) ((T x).positive b.val)).le
  have h₂ : (1 - r.fresh) * (T x).mass b.val ≤ (r.apply (T x)).mass b :=
    le_add_of_nonneg_right (mul_nonneg (r.positive.le.trans (r.residual_lower _))
      (r.coin.positive _).le)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_pos (p.positive x) ((p.bind T).positive b.val)).le
  linarith only [h₁, h₃]

theorem loss_bound (p : Law X) (q : Law Y) (T : X → Law A) {W : X × Y → ℝ}
    (hW : StochasticRows q W) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : r.Accepts (p.bind T) ρ) (b : ↥r.keep) :
    loss p q (fun x => r.apply (T x)) W b ≤ loss p q T W b.val + 4 * ρ := by
  have hd := Law.distance_of_domination _ _ hρ (r.posterior_domination p T h b)
  exact (hW.loss_change p T _ b.val b).trans
    (add_le_add_right (by linarith only [hd]) _)

/-- Strict acceptance at the limiting table transfers to all late
tables because only finitely many coordinates occur. -/
theorem eventually_accepts {D : Type*} {l : Filter D} {p : Law A} {P : D → Law A}
    {ρ : ℝ} (hp : ∀ a, Tendsto (fun n => (P n).mass a) l (𝓝 (p.mass a)))
    (h : ∀ b : ↥r.keep, (1 - ρ) * (r.apply p).mass b < (1 - r.fresh) * p.mass b.val) :
    ∀ᶠ n in l, r.Accepts (P n) ρ := by
  have hw : Tendsto (fun n => (P n).weight r.keep) l (𝓝 (p.weight r.keep)) :=
    tendsto_finsetSum r.keep fun a _ => hp a
  apply eventually_all.mpr
  intro b
  have hu := (hp b.val).const_mul (1 - r.fresh)
  have hv := ((hw.const_mul (1 - r.fresh)).const_sub 1).mul_const (r.coin.mass b)
  exact (((hu.add hv).const_mul (1 - ρ)).eventually_lt hu (h b)).mono fun _ he => he.le

end Repair
end UniqueCFT.Report
end
