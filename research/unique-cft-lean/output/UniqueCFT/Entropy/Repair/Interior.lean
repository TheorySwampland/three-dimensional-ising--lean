module

public import UniqueCFT.Entropy.Repair.Positive

/-! Expression for the unweighted interior cost in physical coordinates.
Eight angular intervals suffice, one at each end of each short arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Geometry.RepairField Sweep Set

def halves (F : RepairField) (p u v : Plane) (s β : ℝ) : ℝ :=
  F.halfMass p u s 1 β (opening u v) +
    F.halfMass (arcEnd p u v s) v s (-1) β (opening u v)

def interior (F : RepairField) (R r a β : ℝ) : ℝ :=
  halves F (p₀ R r a) (n₀ a) (n₁ a) r β +
  halves F (p₁ R r a) (n₁ a) (n₂ a) (-R) β +
  halves F (p₂ R r a) (n₂ a) (n₃ a) r β +
  halves F (p₃ R r a) (n₃ a) (n₄ a) (-R) β

variable {S : Finset Site → ℝ} {N M R r a β : ℝ} {F : RepairField}

theorem Positive.interior_eq (h : Positive F R r a) (hR : 0 < R) (hr : 0 < r)
    (ha : Tiny a) (hb : 0 ≤ β) (hw : β ≤ 2*a) :
    (F.remainder R r a β).mass = interior F R r a β := by
  have h₁ := F.halves ha.zero.chart ha.first.chart
    (mul_pos hr (by linarith [ha.pos, ha.one])) hb
    ((show β ≤ angle (n₁ a) - angle (n₀ a) by linarith [ha.pos, ha.one]).trans (le_abs_self _))
    h.first
  have h₂ := F.halves ha.first.chart ha.second.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [ha.pos, ha.two])) hb
    ((show β ≤ -(angle (n₂ a) - angle (n₁ a)) by linarith [ha.pos, ha.two]).trans (neg_le_abs _))
    h.second
  have h₃ := F.halves ha.second.chart ha.third.chart
    (mul_pos hr (by linarith [ha.pos, ha.three])) hb
    ((show β ≤ angle (n₃ a) - angle (n₂ a) by linarith [ha.pos, ha.three]).trans (le_abs_self _))
    h.third
  have h₄ := F.halves ha.third.chart ha.last.chart
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith [ha.pos, ha.four])) hb
    ((show β ≤ -(angle (n₄ a) - angle (n₃ a)) by linarith [ha.pos, ha.four]).trans (neg_le_abs _))
    h.fourth
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) h₁ h₂) h₃) h₄

theorem cost (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (ho : Ordered a)
    (hb : 0 ≤ β) (hw : β ≤ 2*a) :
    (sample hm hn hR hr ho.toTiny β).cost =
      (R+r) * interior (field hm (chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny) N) R r a β := by
  have hp := positive hs hm he hn (patch_chart (mul_pos hn hR) (mul_pos hn hr) ho.toTiny) ho
  exact congrArg ((R+r) * ·) (hp.interior_eq hR hr ho.toTiny hb hw)

end UniqueCFT.Entropy.Repair
end
