module

public import UniqueCFT.Entropy.Loop.TorqueBracket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Panels in Lipschitz coordinates. The first coordinate is distance
along the panel, the second is the transverse offset. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Panel

open Set MeasureTheory Filter

structure Chart (K : ℝ) where
  x : ℂ → ℝ
  y : ℂ → ℝ
  mark : ℝ → ℝ → ℂ
  x_measurable : Measurable x
  y_measurable : Measurable y
  x_bound : ∀ z w, |x z - x w| ≤ K*‖z-w‖
  y_bound : ∀ z w, |y z - y w| ≤ K*‖z-w‖
  close : ∀ z s t, ‖z-mark s t‖ ≤ K*(|x z - s| + |y z - t|)
  constant : 1 ≤ K

namespace Chart

variable {K L : ℝ} {z w : ℂ} (c : Chart K)

include c in
theorem positive : 0 < K := zero_lt_one.trans_le c.constant

theorem bounded {A : Set ℂ} {R : ℝ}
    (h : ∀ z ∈ A, |c.x z| + |c.y z| ≤ R) : Bornology.IsBounded A := by
  refine isBounded_iff_forall_norm_le.mpr ⟨K*R+‖c.mark 0 0‖,fun z hz => ?_⟩
  refine (norm_le_norm_sub_add z (c.mark 0 0)).trans (add_le_add_left ?_ _)
  have he := c.close z 0 0
  rw [sub_zero,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (h z hz) c.positive.le)

theorem coordinate (z w : ℂ) :
    (-K*‖z-w‖ ≤ c.x z - c.x w ∧ c.x z - c.x w ≤ K*‖z-w‖) ∧
    (-K*‖z-w‖ ≤ c.y z - c.y w ∧ c.y z - c.y w ≤ K*‖z-w‖) := by
  simp only [neg_mul]
  exact ⟨abs_le.mp (c.x_bound z w),abs_le.mp (c.y_bound z w)⟩

def aperture (K : ℝ) := 32*K*K

include c in
theorem aperture_one : 1 ≤ aperture K := by
  rw [aperture]
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) c.constant) c.constant

def guarded (z : ℂ) (B : Set ℂ) (L s t : ℝ) : Prop :=
  ‖z-c.mark s t‖ ≤ aperture K * L ∧
    ∀ w ∈ B, ‖z-c.mark s t‖ ≤ aperture K * ‖z-w‖

theorem guard {B : Set ℂ} {s t r : ℝ} (hL : 0 < L)
    (hr : |c.x z - s| + |c.y z - t| ≤ r) (hu : r ≤ 32*L)
    (hd : ∀ w ∈ B, r ≤ 32*(K*‖z-w‖)) : c.guarded z B L s t := by
  have h := (c.close z s t).trans (mul_le_mul_of_nonneg_left hr c.positive.le)
  constructor
  · refine h.trans (mul_le_mul_of_nonneg_left (hu.trans ?_) c.positive.le
      |>.trans_eq (show K*(32*(K*L)) = aperture K * L by rw [aperture]; ring))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hL.le c.constant) (by norm_num)
  intro w hw
  exact h.trans ((mul_le_mul_of_nonneg_left (hd _ hw) c.positive.le).trans_eq
    (by rw [aperture]; ring))

theorem separate {A B : Set ℂ} {d : ℝ}
    (h : ∀ z ∈ A, c.guarded z B L 0 0 ∨ c.guarded z B L L d) :
    Separated (aperture K) L A B := by
  refine ⟨{c.mark 0 0,c.mark L d}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
  intro z hz
  rcases h z hz with h | h
  · exact ⟨_, Finset.mem_insert_self _ _, h⟩
  exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), h⟩

end Chart
end UniqueCFT.Entropy.Sweep.Panel
end
