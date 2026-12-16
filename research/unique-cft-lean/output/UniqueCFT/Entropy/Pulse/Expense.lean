module

public import UniqueCFT.Entropy.Pulse.Placement
import Mathlib.Tactic.Linarith

/-!
# Controlling both readings by the cost of the displaced rails

Moving a pair of rails changes the two exterior cuts by the increment
seen on the fixed arms. The same movement changes the signed correction
by the charge with the cap attached. Keeping their sum in the extended
reals avoids any finiteness assumption on all intermediate shapes.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Placement

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι] {r : RailFamily Ω ι} (a : Placement r)
    {i j : ι} {ε : ℝ}

def expense (i j : ι) : ℝ≥0∞ :=
  railCharge Ω r.cap (r.upper i) (r.upper j) (r.lower i) (r.lower j) +
    chargeAt Ω (r.outer i) (r.outer j) (join a.left a.right)

theorem loss_add (v : Vacuum Ω) (hij : i ≤ j) :
    a.loss i = a.loss j + chargeAt Ω (r.outer i) (r.outer j) (join a.left a.right) := by
  have hji := a.segment_anti hij
  have hl := (a.segment_apart i).mono le_rfl (le_join_left _ _)
  have hr := (a.segment_apart i).mono le_rfl (le_join_right _ _)
  have h₁ := v.chain.inclusion (a.start_le j) hji hl a.left_test
  have h₂ := v.chain.inclusion ((a.finish_le j).trans (le_join_left _ a.left))
    (join_mono hji le_rfl) (hr.join_left a.arms) a.right_test
  have h₃ := v.chain.split hji hl hr a.arms a.left_test a.right_test
  have hc (k : ι) : ClosedOver (a.segment k) (join a.left a.right) :=
    (a.piece k).symm ▸ closed_cap (a.outer_apart k)
  have he := Gain.Dual.eq v.dual hji (a.segment_apart i) a.arms_test (hc j) (hc i)
  rw [a.whole, a.whole, h₃] at he
  simp only [spatialGain] at h₁ h₂ he
  rw [loss, loss, external, external, h₁, h₂, he]
  ac_rfl

theorem expense_move (v : Vacuum Ω) (side : Bool) (hij : i ≤ j)
    (he : r.moving (!side) i = r.moving (!side) j) :
    a.expense i j = (a.wedge side hij he).total := by
  let w := a.wedge side hij he
  have hc : railCharge Ω r.cap (r.upper i) (r.upper j) (r.lower i) (r.lower j) =
      w.capped := by
    cases side
    · change r.upper i = r.upper j at he
      rw [railCharge, ← he, chargeAt_self, zero_add]
      rfl
    · change r.lower i = r.lower j at he
      rw [railCharge, ← he, chargeAt_self, add_zero]
      rfl
  have h₂ : chargeAt Ω (r.outer i) (r.outer j) (join a.left a.right) =
      (spatialGain Ω).fee w.A₁ w.A₀ (join w.L w.R) := by
    have h := Gain.Dual.eq v.dual w.shrink (w.left.join_right w.right)
      w.test_arms w.closed₁ w.closed₀
    rw [w.whole₀, w.whole₁] at h
    rw [r.outer_eq side i, r.outer_eq side j]
    have hfix : r.fixed side j = r.fixed side i := congrArg (fun X => join X r.cap) he.symm
    rw [hfix]
    exact h
  rw [expense, hc, h₂]
  exact (w.total_add v.chain v.dual).symm

theorem finite_iff (v : Vacuum Ω) (hij : i ≤ j) (ht : a.expense i j ≠ ⊤) :
    a.loss i ≠ ⊤ ↔ a.loss j ≠ ⊤ := by
  rw [a.loss_add v hij, ENNReal.add_ne_top, and_iff_left (ENNReal.add_ne_top.mp ht).2]

private theorem distance (v : Vacuum Ω) (flat : ι) (hij : i ≤ j) (hf : a.loss j ≠ ⊤)
    (ht : a.expense i j ≠ ⊤) :
    |(a.reading flat i).loss - (a.reading flat j).loss| ≤ (a.expense i j).toReal ∧
    |(a.reading flat i).signed - (a.reading flat j).signed| ≤ (a.expense i j).toReal := by
  obtain ⟨hb,ha⟩ := ENNReal.add_ne_top.mp ht
  rw [reading, reading, a.loss_add v hij, ENNReal.toReal_add hf ha,
    expense, ENNReal.toReal_add hb ha, r.signed_add v flat hij]
  simp only [RailFamily.cost, add_sub_cancel_left, sub_add_cancel_left, abs_neg,
    abs_of_nonneg ENNReal.toReal_nonneg]
  exact ⟨le_add_of_nonneg_left ENNReal.toReal_nonneg, le_add_of_nonneg_right ENNReal.toReal_nonneg⟩

/-- A common smaller shape controls either sign of the original displacement. -/
def Near (i j : ι) (ε : ℝ) : Prop :=
  ∃ k, k ≤ i ∧ k ≤ j ∧ a.expense k i + a.expense k j < ENNReal.ofReal ε

theorem near_bound (v : Vacuum Ω) (flat : ι) (hi : a.loss i ≠ ⊤) (h : a.Near i j ε) :
    a.loss j ≠ ⊤ ∧
    dist (a.reading flat j).loss (a.reading flat i).loss < ε ∧
    dist (a.reading flat j).signed (a.reading flat i).signed < ε := by
  obtain ⟨k,hki,hkj,hk⟩ := h
  obtain ⟨hf,hg⟩ := ENNReal.add_ne_top.mp (ne_top_of_lt hk)
  have hj := (a.finite_iff v hkj hg).mp ((a.finite_iff v hki hf).mpr hi)
  have hs := ENNReal.toReal_lt_toReal (ne_top_of_lt hk) ENNReal.ofReal_ne_top |>.mpr hk
  have hε := ENNReal.ofReal_pos.mp (zero_le.trans_lt hk)
  rw [ENNReal.toReal_add hf hg, ENNReal.toReal_ofReal hε.le] at hs
  have hd {x y z b c : ℝ} (hp : |z-x| ≤ b) (hq : |z-y| ≤ c) (hu : b+c < ε) :
      dist y x < ε := by
    rw [Real.dist_eq]
    exact (abs_sub_le _ z _).trans_lt
      ((add_le_add ((abs_sub_comm y z).le.trans hq) hp).trans_lt ((add_comm c b).trans_lt hu))
  obtain ⟨hl,hr⟩ := a.distance v flat hki hi hf
  obtain ⟨hl',hr'⟩ := a.distance v flat hkj hj hg
  exact ⟨hj, hd hl hl' hs, hd hr hr' hs⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Placement
end
