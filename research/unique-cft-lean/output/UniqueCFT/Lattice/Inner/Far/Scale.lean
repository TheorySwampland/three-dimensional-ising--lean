module

public import UniqueCFT.Lattice.Inner.Far.Reserve
public import UniqueCFT.Entropy.Inner.Far.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The one-quarter power comes from the angular weight divided by
the available sweep depth. The terminal arm and bottom charge carry
higher powers and fit the same upper bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Real Set QFTModel.Ising3D
open UniqueCFT.Selection.FiniteArm UniqueCFT.Selection.FiniteArm.PolygonLabel

variable {g : Column} {b C D X Y T N : ℝ}

theorem one_le_reach (hb : b ∈ Ioc 0 1) : 1 ≤ reach b :=
  one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num : -(1/3:ℝ) ≤ 0)

theorem reach_square (hb : b ∈ Ioc 0 1) :
    b * (reach b)^2 ≤ b^(1/4:ℝ) := by
  have he : b * (reach b)^2 = b^(1/3:ℝ) := by
    unfold reach
    rw [sq, ← rpow_add hb.1]
    simpa only [rpow_one,show (1:ℝ) + (-(1/3)+ -(1/3)) = 1/3 by norm_num] using
      (rpow_add hb.1 1 (-(1/3)+ -(1/3):ℝ)).symm
  rw [he]
  exact rpow_le_rpow_of_exponent_ge hb.1 hb.2 (by norm_num)

theorem reach_linear (hb : b ∈ Ioc 0 1) :
    b * reach b ≤ b^(1/4:ℝ) :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_reach hb) (by norm_num : (2:ℕ) ≠ 0))
    hb.1.le).trans (reach_square hb)

theorem supply_one (ν : CriticalState) (hb : b ∈ Ioc 0 1) (x : ℝ) :
    1 ≤ supply ν b x := by
  have hp (w : ℝ) : 0 ≤ shiftedArm ν w x := (latticeSecant.bounds ν zero_lt_one _).1
  exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
    (one_le_rpow_of_pos_of_le_one_of_nonpos hb.1 hb.2 (by norm_num : -(1/8:ℝ) ≤ 0))
      (hp _)) (hp _)) (hp _)

theorem supply_terminal (ν : CriticalState) (hb : b ∈ Ioc 0 1) (x : ℝ) :
    excess (planeEntropy ν) (2*exp x) ((8*reach b)*(2*exp x)) ≤
      8 * reach b * supply ν b x := by
  have hh : 1 ≤ 8*reach b := by linarith only [one_le_reach hb]
  refine (excess_le_shiftedArm ν two_pos hh x).trans (mul_le_mul_of_nonneg_left ?_
    (zero_le_one.trans hh))
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (rpow_nonneg hb.1.le _)
    (latticeSecant.bounds ν zero_lt_one _).1) (latticeSecant.bounds ν zero_lt_one _).1)

theorem Column.Valid.supply_small (h : g.Valid) (ν : CriticalState) (x : ℝ)
    (hx : g.N = exp x) :
    g.b^(-(1/8):ℝ) + excess (planeEntropy ν) (g.N/1000) (2*(g.N/1000)) +
      excess (planeEntropy ν) g.ρ (2*g.ρ) ≤ 2 * supply ν g.b x := by
  have hp : 0 < depthRatio g.b := div_pos (rpow_pos_of_pos h.edge.1 _) (by norm_num)
  have hρ : g.ρ = depthRatio g.b * exp x := by rw [h.depth_eq,hx,depthRatio]; ring
  rw [hρ,hx,show exp x/1000 = (1/1000)*exp x by ring,supply]
  have hz : 0 ≤ shiftedArm ν 2 x := (latticeSecant.bounds ν zero_lt_one _).1
  linarith only [excess_le_shiftedArm ν (by norm_num : (0:ℝ) < 1/1000) one_le_two x,
    excess_le_shiftedArm ν hp one_le_two x, hz, rpow_pos_of_pos h.edge.1 (-(1/8):ℝ)]

theorem Column.Valid.sweep_ratio (h : g.Valid) :
    g.b * g.N / g.ρ = 10000 * g.b^(1/4:ℝ) := by
  have he : g.b^(1/4:ℝ) * g.b^(3/4:ℝ) = g.b := by
    rw [← rpow_add h.edge.1,show (1:ℝ)/4+3/4=1 by norm_num,rpow_one]
  rw [div_eq_iff h.depth_pos.ne',h.depth_eq]
  linarith only [congrArg (fun a => a*g.N) he]

theorem Column.Valid.collect (h : g.Valid) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (ht : 1 ≤ T) (hx : X ≤ 2*T) (hy : Y ≤ 8*reach g.b*T) :
    2*g.b * (2/g.ρ * (g.N * (C*X) + D * g.ρ * (reach g.b)^2) + Y) ≤
      (80000*C + 4*D + 16) * g.b^(1/4:ℝ) * T := by
  have hb : g.b ∈ Ioc 0 1 := ⟨h.edge.1,h.b_small⟩
  have hr := h.depth_pos
  have he : 2*g.b * (2/g.ρ * (g.N * (C*X) + D * g.ρ * (reach g.b)^2) + Y) =
      4*C*(g.b*g.N/g.ρ)*X + 4*D*(g.b*(reach g.b)^2) + 2*g.b*Y := by
    field_simp
    ring
  rw [he,h.sweep_ratio]
  have hu := rpow_nonneg hb.1.le (1/4:ℝ)
  have h₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ C * g.b^(1/4:ℝ) from mul_nonneg hc hu)
  have h₂ := mul_le_mul_of_nonneg_left
    ((reach_square hb).trans (le_mul_of_one_le_right hu ht)) hd
  have h₃ := mul_le_mul_of_nonneg_right (reach_linear hb) (zero_le_one.trans ht)
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hy hb.1.le]

end UniqueCFT.Entropy.Sweep.Inner.Far
end
