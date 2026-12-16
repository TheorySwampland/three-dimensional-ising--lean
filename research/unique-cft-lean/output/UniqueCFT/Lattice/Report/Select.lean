module

public import UniqueCFT.Lattice.Report.Loss
public import UniqueCFT.Lattice.Report.Bridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Selecting one observation shell and a fixed set of good letters.
The selection uses only limiting finite table values. The microscopic
conditional errors need not have limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter
open scoped Topology Classical

/-- One small increment among a finite chain of uniformly bounded
density energies. The bound on the errors is fixed before selecting
the layer. -/
theorem exists_small_increment {H e : ℕ → ℝ} {m : ℕ} {ρ C : ℝ}
    (hm : 0 < m) (hlong : 4 * C ^ 2 ≤ m * ρ ^ 3)
    (h₀ : 0 ≤ H 0) (hm' : H m ≤ C ^ 2)
    (hstep : ∀ j < m, e j ≤ H (j + 1) - H j + ρ ^ 3 / 4) :
    ∃ j < m, e j ≤ ρ ^ 3 / 2 := by
  by_contra! hn
  have hh : ∑ _ ∈ Finset.range m, ρ ^ 3 / 4 <
      ∑ j ∈ Finset.range m, (H (j + 1) - H j) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hm.ne') ?_
    intro j hj
    have hj' := Finset.mem_range.mp hj
    linarith only [hn j hj', hstep j hj']
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_range_sub H] at hh
  linarith only [hh, h₀, hm', hlong]

variable {A : Type*} [Fintype A]

/-- The label set retained at a limiting finite table. -/
def good (p : Law A) (e : A → ℝ) (ρ : ℝ) : Finset A :=
  Finset.univ.filter fun a => e a ≤ ρ ^ 2 * p.mass a

@[simp] theorem mem_good {p : Law A} {e : A → ℝ} {ρ : ℝ} {a : A} :
    a ∈ good p e ρ ↔ e a ≤ ρ ^ 2 * p.mass a := by simp [good]

def Law.weight (p : Law A) (G : Finset A) : ℝ := ∑ a ∈ G, p.mass a

theorem Law.weight_le (p : Law A) (G : Finset A) : p.weight G ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun _ _ _ => (p.positive _).le)).trans_eq p.total

theorem Law.weight_pos (p : Law A) {G : Finset A} (h : G.Nonempty) : 0 < p.weight G :=
  Finset.sum_pos (fun _ _ => p.positive _) h

theorem good_weight (p : Law A) {e : A → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hn : ∀ a, 0 ≤ e a) (he : ∑ a, e a ≤ ρ ^ 3 / 2) :
    1 - ρ / 2 ≤ p.weight (good p e ρ) := by
  let G := good p e ρ
  have hbad : ρ ^ 2 * p.weight Gᶜ ≤ ρ ^ 3 / 2 := by
    rw [Law.weight, Finset.mul_sum]
    refine le_trans ?_ ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Gᶜ)
      (fun a _ _ => hn a)).trans he)
    exact Finset.sum_le_sum fun a ha =>
      (lt_of_not_ge fun h => Finset.mem_compl.mp ha (mem_good.mpr h)).le
  have hle : p.weight Gᶜ ≤ ρ / 2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hρ)
    exact hbad.trans_eq (by ring)
  have hsum : p.weight G + p.weight Gᶜ = 1 :=
    (Finset.sum_add_sum_compl G p.mass).trans p.total
  change 1 - ρ / 2 ≤ p.weight G
  linarith only [hle, hsum]

theorem good_nonempty (p : Law A) {e : A → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hsmall : ρ < 1)
    (hn : ∀ a, 0 ≤ e a) (he : ∑ a, e a ≤ ρ ^ 3 / 2) : (good p e ρ).Nonempty := by
  have hh := good_weight p hρ hn he
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h] at hh
  simp only [Law.weight, Finset.sum_empty] at hh
  linarith only [hh, hsmall]

/-- Transfer the selected labels to sufficiently late scales. The
finite alphabet stays fixed even when the hidden record space changes. -/
theorem eventually_good {D : Type*} {l : Filter D} {p : Law A} {e : A → ℝ}
    {P : D → Law A} {E : D → A → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hp : ∀ a, Tendsto (fun n => (P n).mass a) l (𝓝 (p.mass a)))
    (he : ∀ a, Tendsto (fun n => E n a) l (𝓝 (e a))) :
    ∀ᶠ n in l, ∀ a ∈ good p e ρ, E n a ≤ 2 * ρ ^ 2 * (P n).mass a := by
  apply (eventually_all_finset _).mpr
  intro a ha
  have hpos := mul_pos (sq_pos_of_pos hρ) (p.positive a)
  exact ((he a).eventually_lt ((hp a).const_mul (2 * ρ ^ 2))
    (by linarith only [mem_good.mp ha, hpos])).mono fun _ h => h.le

/-- A retained label has small microscopic error, with δ chosen using
the old label probability before constructing the new observations. -/
theorem retained_loss {a d e δ ρ : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    (hδ : δ ≤ ρ * a / 4) (he : e ≤ 2 * ρ ^ 2 * a)
    (hd : a * d ≤ 2 * δ + 2 * Real.sqrt (a * e)) : d ≤ 4 * ρ := by
  have hs : Real.sqrt (a * e) ≤ 3 / 2 * ρ * a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_left he ha.le, sq_nonneg (ρ * a)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hδ, hd, hs, mul_pos hρ ha]

end UniqueCFT.Report
end
