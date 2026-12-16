module

public import UniqueCFT.Entropy.Pulse.Expense

/-! The cost controlling an approximation is a pair of ordinary
one-sided charges with both exterior arms attached to the cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Placement

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι : Type*} [Preorder ι] {r : RailFamily Ω ι} (a : Placement r)
    {i j : ι}

theorem expense_eq (v : Vacuum Ω) (hij : i ≤ j) :
    a.expense i j = railCharge Ω (join r.cap (join a.left a.right))
      (r.upper i) (r.upper j) (r.lower i) (r.lower j) := by
  let X := join a.left a.right
  have hs : Apart (join (r.upper j) (r.lower j)) X := by
    have he := a.outer_apart j
    rw [RailFamily.outer, ← join_assoc] at he
    exact he.mono (le_join_left _ _) le_rfl
  have hz : Apart r.cap X :=
    (a.outer_apart j).mono ((le_join_right _ _).trans (le_join_right _ _)) le_rfl
  have ht := spatial_approximable a.arms_test
  have hu := r.upper_mono hij
  have hl := r.lower_mono hij
  have he := v.recovery.split v.unit v.finite (adjoins Ω) (join_mono hu hl)
    ((r.upper_cap j).join_left (r.lower_cap j)) hs hz r.cap_test ht
  rw [expense, railCharge_eq v hu hl (r.apart j) (r.upper_cap j) (r.lower_cap j)
      (r.upper_test j) (r.lower_test i) r.cap_test,
    railCharge_eq v hu hl (r.apart j)
      ((r.upper_cap j).join_right (hs.mono (le_join_left _ _) le_rfl))
      ((r.lower_cap j).join_right (hs.mono (le_join_right _ _) le_rfl))
      (r.upper_test j) (r.lower_test i) (v.recovery.join_approximable r.cap_test ht hz)]
  rw [join_assoc (r.upper i), join_assoc (r.upper j)] at he
  rw [he, add_assoc]
  rfl

@[simp] theorem expense_self (i : ι) : a.expense i i = 0 := by
  simp [expense, railCharge, chargeAt_self]

theorem near_self (i : ι) {ε : ℝ} (hε : 0 < ε) : a.Near i i ε :=
  ⟨i, le_rfl, le_rfl, by simpa using hε⟩

end UniqueCFT.Entropy.PulseWord.Algebra.Placement
end
