module

public import UniqueCFT.Lattice.Collar.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common interval of pad widths for the simultaneous comparison.
The far level decreases fast enough to compensate for the contraction
of the whole state, while the near level increases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Entropy.Sweep.Curve

def lowCut (ρ : ℝ) := (4/3)*ρ

def highCut (a ρ : ℝ) := 11*a/3-2*ρ

def levels (a : ℝ) := Icc a ((1+1/128)*a)

variable {p : LineCut} {r a ρ σ : ℝ}

theorem levels_bend (ha : 0 < a) (hρ : ρ ∈ levels a) (hp : p.ρ = ρ) :
    p.Bend (lowCut ρ) (highCut a ρ) := by
  constructor <;> simp only [lowCut,highCut] <;> linarith only [ha,hρ.1,hρ.2,hp]

theorem levels_order (hr : 0 < r) (ha : 0 < a) (hρ : ρ ∈ levels a) (hσ : σ ∈ levels a)
    (hlt : ρ < σ) :
    (r+ρ)/(r+σ)*lowCut ρ < lowCut σ ∧ highCut a σ < (r+ρ)/(r+σ)*highCut a ρ := by
  have h₁ := ha.trans_le hρ.1
  have h₂ := ha.trans_le hσ.1
  have hd := add_pos hr h₂
  constructor
  · have hk : (r+ρ)/(r+σ) ≤ 1 := (div_le_one hd).mpr (by linarith only [hlt])
    exact (mul_le_of_le_one_left (show 0 ≤ lowCut ρ by unfold lowCut; positivity) hk).trans_lt
      (by unfold lowCut; linarith only [hlt])
  · rw [div_mul_eq_mul_div,lt_div_iff₀ hd]
    have hm : 0 < 2*r+2*ρ+2*σ-11*a/3 := by linarith only [hr,hρ.1,hσ.1,ha]
    unfold highCut
    linarith only [mul_pos (sub_pos.mpr hlt) hm]

end UniqueCFT.Geometry.Collar.Band
end
