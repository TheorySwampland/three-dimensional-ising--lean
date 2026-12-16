module

public import UniqueCFT.Lattice.Report.Arc.SiteTail
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Every ordered single-letter change is rapidly decreasing both
in the location of the change and in the spatial seminorms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Path

open QFTModel.Ising3D Null Projection
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {Y : Type} (F : ↥(localized Y)) (a : Y)

def size (q : ℕ) := (2:ℝ)^(q+1) * gauge q F

theorem size_nonneg (q : ℕ) : 0 ≤ size F q :=
  mul_nonneg (by positivity) (apply_nonneg _ _)

theorem change_size (q : ℕ) (j : Site) (x : Site → Y) :
    scale j^q * |orderedChange a F.val j x| ≤ size F q := by
  have hh : 0 ≤ gauge q F := apply_nonneg _ _
  unfold scale size orderedChange
  cases h : latticeRadius j with
  | zero =>
    rw [Nat.cast_zero,add_zero,one_pow,one_mul]
    refine (abs_sub _ _).trans ((add_le_add (gauge_point q F _) (gauge_point q F _)).trans ?_)
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (Nat.succ_le_succ (Nat.zero_le q)))) hh
  | succ n =>
    have hev (k : Site) (hk : k ∈ box n) :
        Function.update (earlier a j x) j (x j) k = earlier a j x k := by
      have hj : k ≠ j := by
        intro e
        have := mem_box_iff_latticeRadius_le.mp hk
        rw [e,h] at this
        omega
      exact Function.update_of_ne hj _ _
    have h₁ : 1+((n+1:ℕ):ℝ) ≤ 2*(1+(n:ℝ)) := by push_cast; linarith
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ q)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_succ q)) (gauge_gap q F hev)
      (by positivity) (by positivity)

theorem change_gap (p : ℕ) (j : Site) (m : ℕ) (x y : Site → Y) (h : ∀ i ∈ box m, x i = y i) :
    (1+(m:ℝ))^p * |orderedChange a F.val j x - orderedChange a F.val j y| ≤
      2*gauge p F := by
  have hp (k : Site) (hk : k ∈ box m) : earlier a j x k = earlier a j y k := by
    simp [earlier,h k hk]
  unfold orderedChange
  rw [sub_sub_sub_comm,two_mul]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)).trans ?_
  rw [mul_add]
  refine add_le_add (gauge_gap p F ?_) (gauge_gap p F hp)
  intro k hk
  by_cases he : k = j
  · subst k
    simp [h j hk]
  rw [Function.update_of_ne he,Function.update_of_ne he,hp k hk]

def changeLocal (j : Site) : ↥(localized Y) :=
  ⟨orderedChange a F.val j,localized_iff.mpr fun p =>
    ⟨2*gauge p F,mul_nonneg (by positivity) (apply_nonneg _ _),fun x => by
      rw [orderedChange,two_mul]
      exact (abs_sub _ _).trans (add_le_add (gauge_point p F _) (gauge_point p F _)),
      change_gap F a p j⟩⟩

theorem local_gauge (p : ℕ) (j : Site) : gauge p (changeLocal F a j) ≤ 2 * gauge p F := by
  apply gauge_le _ _ (mul_nonneg (by positivity) (apply_nonneg _ _))
  intro z
  cases z with
  | point x =>
    rw [Probe.weight,one_pow,one_mul,Probe.point_apply,two_mul]
    exact (abs_sub _ _).trans (add_le_add (gauge_point p F _) (gauge_point p F _))
  | variation m x y h => exact change_gap F a p j m x y h

theorem read_size (q : ℕ) (j : Site) (z : Probe Y) :
    scale j^q * |z.read (changeLocal F a j).val| ≤ 2 * size F q := by
  cases z with
  | point x =>
    exact (change_size F a q j x).trans (le_mul_of_one_le_left (size_nonneg F q) one_le_two)
  | variation m x y h =>
    rw [Probe.variation_apply,two_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg (scale_pos j).le _)).trans ?_
    rw [mul_add]
    exact add_le_add (change_size F a q j x) (change_size F a q j y)

def localCost (p q : ℕ) := max (2*size F (q+q)) (2*gauge (p+p) F)

theorem localCost_nonneg (p q : ℕ) : 0 ≤ localCost F p q :=
  (mul_nonneg (by positivity) (size_nonneg F _)).trans (le_max_left _ _)

theorem change_bound (p q : ℕ) (j : Site) :
    scale j^q * gauge p (changeLocal F a j) ≤ localCost F p q := by
  have hs := scale_pos j
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  refine gauge_le _ _ (div_nonneg (localCost_nonneg _ _ _) (by positivity)) fun z => ?_
  rw [le_div_iff₀ (by positivity),mul_comm,← mul_assoc]
  have hz := z.positive
  rcases le_total (z.weight^p) (scale j^q) with h|h
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity))
      (abs_nonneg _)).trans ?_
    rw [← pow_add]
    exact (read_size F a (q+q) j z).trans (le_max_left _ _)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
    (abs_nonneg _)).trans ?_
  rw [← pow_add]
  exact (gauge_bound _ _ _).trans ((local_gauge F a _ _).trans (le_max_right _ _))

end UniqueCFT.Report.Arc.Path
end
