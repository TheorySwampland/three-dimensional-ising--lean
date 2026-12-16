module

public import UniqueCFT.Geometry.RepairBalanceArc

/-! The full four-arc identity for an arbitrary bounded pressure.
The straight-boundary term telescopes because the initial and final
normal heights agree exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RepairField

open Real FourArc

variable (F : RepairField) {R r a β : ℝ}

theorem integral (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) (hb : 0 ≤ β) (hw : β ≤ 2 * a) :
    chainLoad F.value R r a =
      (F.pressure R r a β).integral R r a (F.bulk r) (F.bulk R) +
      (F.remainder R r a β).moment R r a := by
  have h₁ := F.arc_balance (p₀ R r a) ha.zero.chart ha.first.chart
    (mul_pos hr (by linarith [ha.pos, ha.one])) hb
    ((show β ≤ angle (n₁ a) - angle (n₀ a) by linarith [ha.pos, ha.one]).trans (le_abs_self _))
  have h₂ := F.arc_balance (p₁ R r a) ha.first.chart ha.second.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [ha.pos, ha.two])) hb
    ((show β ≤ -(angle (n₂ a) - angle (n₁ a)) by linarith [ha.pos, ha.two]).trans
      (neg_le_abs _))
  have h₃ := F.arc_balance (p₂ R r a) ha.second.chart ha.third.chart
    (mul_pos hr (by linarith [ha.pos, ha.three])) hb
    ((show β ≤ angle (n₃ a) - angle (n₂ a) by linarith [ha.pos, ha.three]).trans (le_abs_self _))
  have h₄ := F.arc_balance (p₃ R r a) ha.third.chart ha.last.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [ha.pos, ha.four])) hb
    ((show β ≤ -(angle (n₄ a) - angle (n₃ a)) by linarith [ha.pos, ha.four]).trans
      (neg_le_abs _))
  have hs (f : AngularPressure) : f.moment (p₀ R r a) (angle (n₀ a)) (R + 2 * r) (-1) = 0 :=
    base_wing f _ _ _ ha.zero.chart
  have ht (f : AngularPressure) : f.moment (p₄ R r a) (angle (n₄ a)) (R + 2 * r) 1 = 0 := by
    rw [closure]
    exact base_wing f _ _ _ ha.last.chart
  have e₁ : arcEnd (p₀ R r a) (n₀ a) (n₁ a) r = p₁ R r a := rfl
  have e₂ : arcEnd (p₁ R r a) (n₁ a) (n₂ a) (-R) = p₂ R r a := rfl
  have e₃ : arcEnd (p₂ R r a) (n₂ a) (n₃ a) r = p₃ R r a := rfl
  have e₄ : arcEnd (p₃ R r a) (n₃ a) (n₄ a) (-R) = p₄ R r a := rfl
  rw [chainLoad, h₁, h₂, h₃, h₄]
  simp only [e₁, e₂, e₃, e₄, abs_neg, abs_of_pos hr, abs_of_pos hR, initial_height,
    terminal_height, pressure, RepairPressure.integral, chainBulk, JointPressure.moment,
    joint, remainder, RepairRemainder.moment, hs, ht]
  ring

theorem balanced (hR : 0 < R) (hr : 0 < r) (ha : Tiny a) (hb : 0 ≤ β) (hw : β ≤ 2 * a)
    (hz : chainLoad F.value R r a = 0) : (F.sample hR hr a β).Balanced a :=
  (F.integral hR hr ha hb hw).symm.trans hz

end UniqueCFT.Geometry.RepairField
end
