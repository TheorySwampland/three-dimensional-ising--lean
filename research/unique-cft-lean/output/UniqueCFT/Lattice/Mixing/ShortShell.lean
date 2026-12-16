module

public import UniqueCFT.Lattice.Mixing.ShellCost
public import UniqueCFT.Lattice.Mixing.FiniteEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shell odds without a lattice cutoff

At heights below the wiring comparison scale, one covering cell contains
at most a fixed number of lattice points. The finite-energy comparison
covers this range with the same dependence on the aspect ratio.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.PlaneShell

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Record

private theorem cell_card_le {n : ℕ} {b h : ℝ} (ω : Circle × ℂ) (hb : h ≤ b)
    {S : Finset ↥(box n)} (hi : ∀ i ∈ S, 0 ≤ i.val 0) (hH : ∀ i ∈ S, H i.val ≤ 2 * h)
    (hxy : ∀ i ∈ S, ∀ j ∈ S,
      |X ω i.val - X ω j.val| ≤ 30 * h ∧ |Y ω i.val - Y ω j.val| ≤ 30 * h) :
    S.card ≤ (box ⌈90 * b⌉₊).card := by
  rcases S.eq_empty_or_nonempty with h | ⟨j, hj⟩
  · simp [h]
  refine Finset.card_le_card_of_injOn (fun i => i.val - j.val) ?_ ?_
  · intro i hsi
    have hh : |H i.val - H j.val| ≤ 30 * h := by
      have h₁ : 0 ≤ H i.val := abs_nonneg _
      have h₂ : 0 ≤ H j.val := abs_nonneg _
      rw [abs_le]
      constructor <;> linarith only [hH i hsi, hH j hj, h₁, h₂]
    have hs := hxy i hsi j hj
    have h₀ := radius_le_three ω (hi i hsi) (hi j hj) hs.1 hs.2 hh
    have h₃ : (latticeRadius (i.val - j.val) : ℝ) ≤ (⌈90 * b⌉₊ : ℝ) := by
      linarith only [h₀, hb, Nat.le_ceil (90 * b)]
    exact mem_box_iff_latticeRadius_le.mpr (by exact_mod_cast h₃)
  · intro i _ i' _ he
    exact Subtype.ext (sub_left_inj.mp he)

/-- A uniform layer estimate for every positive clearance. -/
theorem exists_layer_all (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ω : Circle × ℂ) (L h : ℝ), 0 ≤ L → 0 < h →
    ∀ {ι : Type*} [Fintype ι] (inCell : ι → Site → Prop),
      (Fintype.card ι : ℝ) ≤ 124 * (1 + L / h) →
      (∀ k i j, inCell k i → inCell k j →
        |X ω i - X ω j| ≤ 30 * h ∧ |Y ω i - Y ω j| ≤ 30 * h) →
    ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) → (∀ i ∈ S, H i.val ≤ 2 * h) →
      (∀ i ∈ S, ∃ k, inCell k i.val) →
      (∀ i ∈ S, ∀ j ∈ T, h ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + L / h))) := by
  obtain ⟨b, A, _, hA, hbig⟩ := exists_layer_bound_of_cells ν
  let D := ((box ⌈90 * b⌉₊).card : ℝ) * (48 * criticalBeta)
  have hd : 0 ≤ D := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) criticalBeta_nonneg)
  refine ⟨max A (124 * D), hA.trans_le (le_max_left _ _), ?_⟩
  intro n ω L h hL hh ι _ inCell hcount hxy S T hi hH hcov hfar
  have hr := add_nonneg zero_le_one (div_nonneg hL hh.le)
  rcases le_total b h with hb | hb
  · exact (hbig n ω L h hL hb inCell hcount hxy S T hi hH hcov hfar).enlarge
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hr))
  have hst : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun i hsi hti => hh.not_ge ?_
    simpa [show latticeRadius 0 = 0 by decide] using hfar i hsi i hti
  let P := fun k => S.filter fun i => inCell k i.val
  have hp (k : ι) : P k ⊆ S := Finset.filter_subset _ _
  have hc : ∀ i ∈ S, ∃ k ∈ Finset.univ, i ∈ P k := by
    intro i hsi
    obtain ⟨k, hk⟩ := hcov i hsi
    exact ⟨k, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hsi, hk⟩⟩
  have hw (k : ι) : BackgroundBound (P k) T (Real.exp D) := by
    have hcard := cell_card_le ω hb (S := P k) (fun i h => hi i (hp k h))
      (fun i h => hH i (hp k h)) (fun i hi j hj =>
        hxy k _ _ (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    exact (cardinal_background (P k) T (hst.mono_left (hp k))).enlarge
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
        (mul_nonneg (by norm_num) criticalBeta_nonneg)))
  refine (BackgroundBound.of_log_cover hst Finset.univ P (fun _ => D) (fun i _ => hp i)
    hc (fun i _ => hw i)).enlarge (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcount hd).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) hr

/-- Uniform comparison on the entire tilted rectangular shell. -/
theorem exists_background_shell_all (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (ω : Circle × ℂ) (x y l t a : ℝ), 0 ≤ l → 0 < a →
      ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) →
      (∀ i ∈ S, H i.val ≤ max l t + 13 * a ∧ |r ω x y l t i.val| ≤ 13 * a + H i.val) →
      (∀ i ∈ S, ∀ j ∈ T, a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
      BackgroundBound S T (Real.exp (C * (1 + max l t / a))) := by
  obtain ⟨A, hA, h⟩ := exists_layer_all.{0} ν
  refine ⟨15 * A, by positivity, ?_⟩
  intro n ω x y l t a hl ha S T hi hsize hfar
  refine stack_background hl ha hA.le hi hsize hfar ?_
  intro s hs P hpi hpH hpr hdist
  have hs' := ha.trans_le hs
  exact h n ω _ s (hl.trans (le_max_left _ _)) hs' (inStrip ω x y l t s)
    (strip_count hl hs' t) (fun _ _ _ h₁ h₂ => h₁.width h₂) P T hpi hpH
    (fun i hsi => exists_strip hs' (hpr i hsi)) hdist

end UniqueCFT.PlaneShell

end
