module

public import UniqueCFT.Entropy.Inner.Far.Fees
public import UniqueCFT.Lattice.Loop.Column.Proximity
public import UniqueCFT.Lattice.Inner.Rectangle.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The four tips cost at most a constant times b^(-1/8). The
coefficient is common to every column, incoming record and radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Real QFTModel.Ising3D UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

variable {g : Column}

private def padding : ℝ := 2 + 20*10000*10^7

private theorem padding_large : 1 ≤ padding := by norm_num [padding]

private theorem ratio (h : g.Valid) : 2 + 20*g.L/(g.ρ/10^7) ≤ padding / g.b^2 := by
  have hb := h.edge.1
  have hp := h.length_pos
  have hc := rpow_pos_of_pos hb (1/12:ℝ)
  have he : 20*g.L/(g.ρ/10^7) = (20*10000*10^7)/(g.b*g.b^(1/12:ℝ)) := by
    rw [ρ,tilt]
    field_simp
    ring
  rw [he,padding,add_div]
  refine add_le_add ((le_div_iff₀ (by positivity)).mpr ?_)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  · linarith only [pow_le_pow_left₀ hb.le h.b_small 2]
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one hb.le h.b_small (by norm_num)) hb.le

private theorem growth (h : g.Valid) :
    1 + log (2+20*g.L/(g.ρ/10^7)) ≤ (17+log padding) * g.b^(-(1/8):ℝ) := by
  have hb := h.edge.1
  have hl := h.length_pos
  have hd := h.depth_pos
  have hp := zero_lt_one.trans_le padding_large
  have hh := log_le_log (by positivity) (ratio h)
  rw [log_div hp.ne' (by positivity),log_pow,Nat.cast_ofNat] at hh
  have hu := one_le_rpow_of_pos_of_le_one_of_nonpos hb h.b_small
    (by norm_num : -(1/8:ℝ) ≤ 0)
  have hw := le_mul_of_one_le_right (log_nonneg padding_large) hu
  have he := add_one_le_exp (log g.b * (-(1/8):ℝ))
  rw [← rpow_def_of_pos hb] at he
  linarith only [hu,hw,he,hh]

theorem exists_fees (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Column, g.Valid → ∀ (r : ℝ) (n : ℕ) (ω : Circle × ℂ),
      g.Fees r (planeBox n) (profile n) (position ω) (C * g.b ^ (-(1/8) : ℝ)) := by
  obtain ⟨C,hC,hb⟩ := Sweep.Column.exists_proximity ν (by norm_num : (1:ℝ) ≤ 10^8)
  have hh := log_nonneg padding_large
  refine ⟨C*4*(17+log padding),by positivity,?_⟩
  intro g h r n ω P Q hp
  have hd : 0 < g.ρ/10^7 := div_pos h.depth_pos (by norm_num)
  have hu : g.ρ/10^7 ≤ 20*g.L := by
    linarith only [h.depth_le,h.scale,h.order_end,h.far_end]
  have hB := hb n ω hd hu hp
  refine ⟨hB.disjoint,fun Z hZ => (hB.bound Z hZ).trans ?_⟩
  have ht : ((g.tips r).card : ℝ) ≤ 4 := by exact_mod_cast g.tips_card r
  rw [mul_assoc (C*4)]
  have h₁ := mul_le_mul_of_nonneg_left (growth h)
    (mul_nonneg hC.le (Nat.cast_nonneg (g.tips r).card))
  exact h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hC.le)
    (mul_nonneg (by positivity) (rpow_nonneg h.edge.1.le _)))

end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
