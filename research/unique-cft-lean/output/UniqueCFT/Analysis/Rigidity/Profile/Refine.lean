module

public import UniqueCFT.Analysis.Rigidity.Profile.Stretch
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare a single fine difference with the coarse one on its
parent cell. Only one higher difference and the error at coincident
nodes enter the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [DecidableEq ι] [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x y : Grid ι} {b : ℕ} {C D : ℝ} {f g : Grid ι → V}

def width (b : ℕ) (l : List ι) := l.length*b + b

theorem refinement (l : List ι) (hb : 0 < b) (hy : Block b (b • x) y)
    (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hh : ∀ i z, Block (width b l) (b • x) z → ‖diff (i::l) f z‖ ≤ C)
    (ha : ∀ z, Block l.length x z → ‖f (b • z)-g z‖ ≤ D) :
    ‖diff l f y - ((b:ℝ)^l.length)⁻¹ • diff l g x‖ ≤
      2*(Fintype.card ι : ℝ)*(width b l*C) + 2^l.length*D := by
  have he : (1:ℝ) ≤ (b:ℝ)^l.length := one_le_pow₀ (by exact_mod_cast hb)
  have hp := zero_lt_one.trans_le he
  have hv (z : Grid ι) (hz : Block (width b l) (b • x) z) :
      ‖diff l f z - diff l f (b • x)‖ ≤ Fintype.card ι*(width b l*C) :=
    hz.bound hc hh
  have ht : ‖diff l (dilate b f) x - ((b:ℝ)^l.length) • diff l f y‖ ≤
      (b:ℝ)^l.length * (2*(Fintype.card ι : ℝ)*(width b l*C)) := by
    apply stretch
    intro z hz
    have h₁ := hv z (hz.mono (Nat.le_add_right _ _))
    have h₂ := hv _ (hy.mono (Nat.le_add_left _ _))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (diff l f (b • x)) _).trans
      ((add_le_add h₁ ((norm_sub_rev _ _).trans_le h₂)).trans_eq (by ring))
  have hj : ‖diff l (dilate b f) x - diff l g x‖ ≤ 2^l.length * D := by
    rw [← show diff l (fun z => dilate b f z - g z) x =
      diff l (dilate b f) x - diff l g x from congrFun (diff_sub l (dilate b f) g) x]
    exact diff_bound l ha
  apply le_of_mul_le_mul_left _ hp
  rw [←norm_smul_of_nonneg hp.le,smul_sub,smul_inv_smul₀ hp.ne',mul_add]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (diff l (dilate b f) x) _).trans
    (add_le_add ((norm_sub_rev _ _).trans_le ht) (hj.trans
      (le_mul_of_one_le_left (by positivity) he)))

end UniqueCFT.Rigidity.Profile
end
