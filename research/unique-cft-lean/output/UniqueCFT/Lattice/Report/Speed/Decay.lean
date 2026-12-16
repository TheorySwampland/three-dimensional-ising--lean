module

public import UniqueCFT.Lattice.Report.Speed.Compare
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Volume and screening estimates at two consecutive radii. The
remaining geometric rate beats the weight used in the target space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast)
open scoped Classical Topology

def decay (w : Weight) := max (w.value⁻¹ ^ 16) (3/4:ℝ)

theorem decay_pos (w : Weight) : 0 < decay w :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) (le_max_right _ _)

theorem weight_decay {w : Weight} (hw : w.value^8 * (3/4) < 1) :
    w.value^8 * decay w < 1 := by
  have hp := w.pos
  rw [decay,mul_max_of_nonneg _ _ (pow_nonneg hp.le _)]
  refine max_lt ?_ hw
  rw [inv_pow,← div_eq_mul_inv,div_lt_iff₀ (by positivity),one_mul]
  exact pow_lt_pow_right₀ w.lo (by decide)

private theorem uniform_inner :
    ∀ᶠ r : ℕ in atTop, ∀ j, 8*r ≤ j →
      Reach.budget (2*r+6) (box j) (box j) ≤ 216 * 2^12 * (3/4:ℝ)^r := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp Reach.variable_geometric
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2] with r hr hr' j hj
  apply (hm j (by omega) (2*r+6) (by omega)).trans
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) hj)
    (by positivity : (0:ℝ) ≤ 216 * 2^(2*r+6+6))).trans ?_
  rw [show 2*r+6+6 = 12+2*r by omega,pow_add,pow_mul,pow_mul,← mul_assoc,mul_assoc,
    ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by norm_num) _) (by positivity)

variable {ν : CriticalState} {p : NormalizationTest} (P : Protocol ν p) (w : Weight)

theorem expense_geometric :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ j, 8*r ≤ j →
      expense P w r j ≤ C * (decay w)^r := by
  let C := 216 * (2:ℝ)^12
  let B := 3 * (216 * (2:ℝ)^7) / P.menu.floor^2
  have hC : 0 < C := by unfold C; positivity
  have hB : 0 < B := by unfold B; have := P.menu.pos; positivity
  refine ⟨2 + 4*C + B,by positivity,?_⟩
  filter_upwards [uniform_inner,Reach.eventually_geometric 1] with r hh ho j hj
  have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/4)
    (le_max_right (w.value⁻¹ ^ 16) (3/4:ℝ)) r
  have he (k) (hk : 8*r ≤ k) :
      Reach.budget (2*r+6) (box k) (box k) ≤ C * (decay w)^r :=
    (hh k hk).trans (mul_le_mul_of_nonneg_left hl hC.le)
  have hu : outerPrice P r ≤ B * (decay w)^r := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl hB.le)
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 3))
      (sq_nonneg P.menu.floor)).trans_eq (by unfold B; ring)
  have ht : w.value⁻¹ ^ (16*r) ≤ (decay w)^r := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by have := w.pos; positivity) (le_max_left _ _) _
  unfold expense innerPrice
  linarith only [ht,he j hj,he _ le_rfl,hu]

theorem size_le {n r : ℕ} (hn : 0 < n) (hr : 1 ≤ r) :
    ((input n (8*(r+1))).card:ℝ) + (box (8*(r+1))).card ≤
      2 * (36*n+1:ℝ)^3 * (r:ℝ)^3 := by
  have h₁ : ((input n (8*(r+1))).card:ℝ) ≤ (36*n+1:ℝ)^3 * (r:ℝ)^3 := by
    refine (box_card_cast (n*(8*(r+1)+2))).le.trans ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    have h : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
    linarith only [h,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)]
  have hs : box (8*(r+1)) ⊆ input n (8*(r+1)) :=
    box_sub ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_left _ hn))
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (Finset.card_le_card hs)
  linarith only [h₁,h₂]

theorem bill_decay {n : ℕ} (hn : 0 < n) :
    ∃ C > (0:ℝ), ∀ᶠ r : ℕ in atTop,
      bill P w n r (8*(r+1)) ≤ C * r^3 * (decay w)^r := by
  obtain ⟨B,hB,h⟩ := expense_geometric P w
  refine ⟨8 * (36*n+1:ℝ)^3 * B,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r hr h₁
  refine (mul_le_mul (size_le hn h₁) (mul_le_mul_of_nonneg_left
    (add_le_add (hr _ le_rfl) (hr _ (by omega : 8*r ≤ 8*(r+1)))) (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (add_nonneg (expense_nonneg _ _ _ _) (expense_nonneg _ _ _ _)))
    (by positivity)).trans_eq ?_
  ring

theorem bill_uniform {n : ℕ} (hn : 0 < n) (hw : w.value^8*(3/4)<1) (B : ℝ) (hb : 0 ≤ B) :
    ∃ t : ℝ, 0 < t ∧ w.value^8*t < 1 ∧ ∀ᶠ r : ℕ in atTop,
      B * bill P w n r (8*(r+1)) ≤ t^r := by
  obtain ⟨C,_,hc⟩ := bill_decay P w hn
  have hp := w.pos
  obtain ⟨t,ht,hw'⟩ := exists_between ((lt_div_iff₀' (show 0 < w.value^8 by positivity)).mpr
    (weight_decay hw))
  have ht' := (decay_pos w).trans ht
  refine ⟨t,ht',(lt_div_iff₀' (by positivity)).mp hw',?_⟩
  have hz := (tendsto_pow_const_mul_const_pow_of_lt_one 3
    (div_nonneg (decay_pos w).le ht'.le) ((div_lt_one ht').mpr ht)).const_mul (B*C)
  rw [mul_zero] at hz
  filter_upwards [hc,hz.eventually_le_const zero_lt_one] with r hr he
  apply (mul_le_mul_of_nonneg_left hr hb).trans
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (pow_pos ht' r),one_mul] at he
  linarith only [he]

end UniqueCFT.Report.Radial.Step
end
