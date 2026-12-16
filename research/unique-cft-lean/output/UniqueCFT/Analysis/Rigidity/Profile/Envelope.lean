module

public import UniqueCFT.Analysis.Rigidity.Profile.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A lattice stencil has bounded diameter. For a Lipschitz gap the
separation of its center is bounded by a fixed multiple of the
regularized separation at any of its nodes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set Metric

variable {ι : Type*} [Fintype ι] {x y : Point ι} {z w : Grid ι}
    {m n b : ℕ} {r L : ℝ} {δ : Gap ι}

def size (x : Point ι) := 1 + ‖x‖

theorem size_pos (x : Point ι) : 0 < size x := by unfold size; positivity

theorem size_near (h : dist x y ≤ r) : size x ≤ (1+r)*size y := by
  have hr := dist_nonneg.trans h
  rw [dist_eq_norm] at h
  unfold size
  linarith only [h,norm_le_norm_sub_add x y,mul_nonneg hr (norm_nonneg y)]

theorem size_scale (h : 1 ≤ r) (x : Point ι) : size (r • x) ≤ size x*r := by
  unfold size
  rw [norm_smul_of_nonneg (zero_le_one.trans h)]
  linarith only [h]

theorem Block.distance (h : Block m z w) : dist (realPoint w) (realPoint z) ≤ m := by
  apply (dist_pi_le_iff (Nat.cast_nonneg m)).mpr
  intro i
  rw [realPoint,realPoint,Real.dist_eq,abs_of_nonneg]
  · exact sub_le_iff_le_add'.mpr (by exact_mod_cast (h i).2)
  exact sub_nonneg.mpr (by exact_mod_cast (h i).1)

theorem Band.distance (hb : 2 ≤ b) (h : Band m (cell b n x) z) :
    dist (realPoint z) ((b:ℝ)^n • x) ≤ (m:ℝ)+1 := by
  have hp := pow_pos (base_pos hb) n
  have hd := (le_div_iff₀' hp).mp (h.site_dist hb)
  rw [realPoint_site hb n z,dist_eq_norm,←smul_sub,norm_smul_of_nonneg hp.le,←dist_eq_norm]
  exact hd

def Stable (δ : Gap ι) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y, δ.val x ≤ δ.val y + L*dist x y

def spacing (δ : Gap ι) (z : Grid ι) := max 1 (δ.val (realPoint z))

omit [Fintype ι] in
theorem spacing_one (δ : Gap ι) (z : Grid ι) : 1 ≤ spacing δ z := le_max_left _ _

omit [Fintype ι] in
theorem spacing_pos (δ : Gap ι) (z : Grid ι) : 0 < spacing δ z :=
  zero_lt_one.trans_le (spacing_one δ z)

theorem Stable.point (h : Stable δ L) (hd : dist (realPoint z) x ≤ r) :
    δ.val x ≤ spacing δ z + L*r := by
  rw [dist_comm] at hd
  exact (h.2 _ _).trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hd h.1))

theorem Stable.band (h : Stable δ L) (hb : 2 ≤ b) (hz : Band m (cell b n x) z) :
    extent z ≤ ((m:ℝ)+2)*size x*(b:ℝ)^n ∧
    δ.val x*(b:ℝ)^n ≤ (1+L*((m:ℝ)+1))*spacing δ z := by
  have hd := hz.distance hb
  refine ⟨(size_near hd).trans ?_,?_⟩
  · rw [show 1+((m:ℝ)+1) = m+2 by ring,mul_assoc]
    exact mul_le_mul_of_nonneg_left (size_scale (one_le_pow₀ (base_one hb).le) _) (by positivity)
  rw [mul_comm,←δ.scale _ (pow_pos (base_pos hb) n),add_mul,one_mul]
  exact (h.point hd).trans (add_le_add le_rfl
    (le_mul_of_one_le_right (mul_nonneg h.1 (by positivity)) (spacing_one _ _)))

end UniqueCFT.Rigidity.Profile
end
