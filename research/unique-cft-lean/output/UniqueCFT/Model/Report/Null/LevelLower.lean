module

public import UniqueCFT.Model.Report.Null.LevelGap
public import UniqueCFT.Model.Report.Null.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Below and including level three the joint parity excludes all
positive translation orders, except the second difference at level
two, where the remaining spin-even section is constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level spin mem_level_iff spin_twice)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

private theorem lower_odd {H : Type} [AddCommMonoid H] [Module ℝ H]
    (T : Module.End ℝ H) (x : H) (hx : x = T x) :
    (1 + (-1:ℝ) • T : Module.End ℝ H) x = 0 := by
  rw [LinearMap.add_apply,one_apply_eq_self,LinearMap.smul_apply,← hx]
  calc
    x + (-1:ℝ) • x = (1+(-1):ℝ) • x := by rw [add_smul,one_smul]
    _ = 0 := by rw [add_neg_cancel,zero_smul]

theorem spin_projected (x : level hcf.1 d) :
    levelSpin hμ hcf d ((1 + levelSpin hμ hcf d) x) = (1 + levelSpin hμ hcf d) x := by
  apply Subtype.ext
  change spin hμ (x.val + spin hμ x.val) = x.val + spin hμ x.val
  rw [map_add,spin_twice,add_comm]

set_option maxHeartbeats 500000 in
theorem level_parity_lower {k : ℕ} (hk : 0 < k) (hd : d ≤ 3) (hx : k = 2 → d ≠ 2) :
    ∀ x, (1 + ((-1:ℝ)^k) • levelInvert hμ hcf (d-k) : Module.End ℝ (level hcf.1 (d-k)))
      ((1 + levelSpin hμ hcf (d-k)) x) = 0 := by
  intro x
  let e := d-(k:ℝ)
  let y := (1 + levelSpin hμ hcf e) x
  have he : _root_.UniqueCFT.Radial.Even hμ y.val := congrArg Subtype.val (spin_projected hμ hcf x)
  have hr : k = 1 ∨ k = 3 ∨ k = 2 ∨ 4 ≤ k := by omega
  rcases hr with h | h | h | h
  · have hp : e ≤ 2 := by unfold e; rw [h,Nat.cast_one]; linarith
    rw [show (-1:ℝ)^k = -1 by rw [h,pow_one]]
    exact lower_odd (H := ↥(level hcf.1 e)) (levelInvert hμ hcf e) y
      (sub_eq_zero.mp (odd_projection hμ hcf hp y he))
  · have hp : e ≤ 2 := by unfold e; rw [h]; norm_num; linarith
    rw [show (-1:ℝ)^k = -1 by rw [h]; norm_num]
    exact lower_odd (H := ↥(level hcf.1 e)) (levelInvert hμ hcf e) y
      (sub_eq_zero.mp (odd_projection hμ hcf hp y he))
  · have hp : e ≤ 1 := by unfold e; rw [h]; norm_num; linarith
    have hne : e ≠ 0 := by
      unfold e
      rw [h,sub_ne_zero]
      simpa only [Nat.cast_ofNat] using hx h
    rcases lt_or_gt_of_ne hne with hl|hl
    · exact negative_level hμ hcf hl _
    have hz : y = 0 := Subtype.ext (((mem_level_iff hμ hcf).mp y.property).even_zero hμ hl hp he)
    exact (congrArg (1 + ((-1:ℝ)^k) • levelInvert hμ hcf e : Module.End ℝ (level hcf.1 e))
      hz).trans (map_zero _)
  have hk' : (4:ℝ) ≤ k := by exact_mod_cast h
  exact negative_level hμ hcf (by linarith) _

theorem section_spin_constant {P : Protocol ν p} {K : Kernel P.menu.A} {R : ℝ}
    (hL : Local K R) (h : Realized P μ K) (x : level hcf.1 0) :
    ∃ c : ℝ, radialSection hμ hcf hL h 0 ((1 + levelSpin hμ hcf 0) x) = c • Arc.one P.menu.A :=
  section_zero_even hμ hcf hL h _ (spin_projected hμ hcf x)

end UniqueCFT.Report.Null
end
