module

public import UniqueCFT.Lattice.Report.Speed.Source
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A recoding which respects all rooted cubes acts by a bounded
linear operator on the radial space, even if it does not fix the
anchor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Radial
open scoped Classical ENNReal

variable {A : Type} [Fintype A] (w : Weight) (a : A) (u : Space A)

theorem read_diff {x y : Site → A} {n : ℕ} (h : ∀ j ∈ around 0 n, x j = y j) :
    w.value^(n+1) * |read w x u - read w y u| ≤ 2 * w.cost * ‖u‖ := by
  have he : ∑ k ∈ Finset.range (n+1), term w x u k =
      ∑ k ∈ Finset.range (n+1), term w y u k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    apply congrArg (fun t => w.value⁻¹ ^ k * u k t)
    funext j
    exact h _ (mem_around.mpr ((mem_around.mp j.property).trans (Nat.le_of_lt_succ
      (Finset.mem_range.mp hk))))
  have h₁ := read_truncation w u x (n+1)
  have h₂ := read_truncation w u y (n+1)
  rw [he] at h₁
  rw [← le_inv_mul_iff₀ (pow_pos w.pos _),← inv_pow]
  exact (abs_sub_le _ (∑ k ∈ Finset.range (n+1), term w y u k) _).trans (by
    rw [abs_sub_comm _ (read w y u)]
    linarith only [h₁,h₂])

structure Recoding (A : Type) where
  act : (Site → A) → (Site → A)
  localize : ∀ (n : ℕ) (x y : Site → A), (∀ j ∈ around 0 n, x j = y j) →
    ∀ j ∈ around 0 n, act x j = act y j

namespace Recoding

variable (R : Recoding A)

def row (n : ℕ) (y : Table A n) : ℝ :=
  w.value^n * layer a (fun x => read w (R.act x) u) n y

theorem row_bound (n : ℕ) : ‖R.row w a u n‖ ≤ (2*w.cost)*‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (mul_nonneg zero_le_two w.cost_pos.le) (norm_nonneg _))).mpr ?_
  intro y
  rw [row,Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos w.pos _)]
  cases n with
  | zero =>
    rw [pow_zero,one_mul,layer]
    exact (read_bound _ _ _).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left w.cost_pos.le one_le_two) (norm_nonneg _))
  | succ n =>
    rw [layer]
    exact read_diff w u (R.localize n _ _ (fun _ hj => (cut_eq a _ hj).symm))

def image : Space A :=
  ⟨R.row w a u,memℓp_infty ⟨_,Set.forall_mem_range.mpr (R.row_bound w a u)⟩⟩

set_option synthInstance.maxHeartbeats 100000 in
def pull : Space A →L[ℝ] Space A :=
  LinearMap.mkContinuous
    { toFun := R.image w a
      map_add' := by
        intro u v
        apply lp.ext
        funext n y
        change R.row w a (u+v) n y = R.row w a u n y + R.row w a v n y
        cases n <;> simp only [row,layer,map_add,add_sub_add_comm,mul_add]
      map_smul' := by
        intro c v
        apply lp.ext
        funext n y
        change R.row w a (c • v) n y = c * R.row w a v n y
        cases n <;> simp only [row,layer,map_smul,smul_eq_mul,← mul_sub,mul_left_comm _ c] }
    (2*w.cost) (by
      intro v
      exact lp.norm_le_of_forall_le (mul_nonneg (mul_nonneg zero_le_two w.cost_pos.le)
        (norm_nonneg _)) (R.row_bound w a v))

theorem pull_apply (n : ℕ) (y : Table A n) :
    R.pull w a u n y = w.value^n * layer a (fun x => read w (R.act x) u) n y := rfl

end Recoding
end UniqueCFT.Report.Projection
end
