module

public import UniqueCFT.Analysis.Rigidity.Profile.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Homogeneous separation functions allow several marks and also
short-distance kernels with a marked origin. Near a fixed separated
configuration the lattice separation grows at the mesh rate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Filter Set Metric
open scoped Topology

structure Gap (ι : Type*) where
  val : Point ι → ℝ
  continuous : Continuous val
  scale : ∀ t : ℝ, 0 < t → ∀ x, val (t • x) = t * val x

variable {ι : Type*} {b : ℕ} {x : Point ι}

def realPoint (z : Grid ι) : Point ι := fun i => (z i : ℝ)

theorem realPoint_smul (m : ℕ) (z : Grid ι) :
    realPoint (m • z) = (m:ℝ) • realPoint z := by
  funext i
  simp only [realPoint,Pi.smul_apply,smul_eq_mul]
  rw [nsmul_eq_mul]
  push_cast
  rfl

theorem realPoint_site (hb : 2 ≤ b) (n : ℕ) (z : Grid ι) :
    realPoint z = (b:ℝ)^n • site b n z := by
  funext i
  simp only [realPoint,site,Pi.smul_apply,smul_eq_mul,
    mul_div_cancel₀ _ (pow_ne_zero _ (base_pos hb).ne')]

theorem site_refine (hb : 2 ≤ b) (n m : ℕ) (z : Grid ι) :
    site b (n+m) ((b^m) • z) = site b n z := by
  rw [←cell_refine hb]
  funext i
  have hh : cell b (n+m) (site b n z) i = (b^m:ℕ) • z i := congrFun (cell_refine hb n m z) i
  change (cell b (n+m) (site b n z) i : ℝ)/(b:ℝ)^(n+m) = _
  rw [hh,nsmul_eq_mul,pow_add,site]
  push_cast
  rw [mul_comm ((b:ℝ)^n),mul_div_mul_left _ _ (pow_ne_zero _ (base_pos hb).ne')]

theorem base_one (hb : 2 ≤ b) : (1:ℝ) < b := by exact_mod_cast (by omega : 1 < b)

variable [Fintype ι]

def extent (z : Grid ι) := 1 + ‖realPoint z‖

theorem extent_pos (z : Grid ι) : 0 < extent z := by unfold extent; positivity

theorem extent_of_scale {s : ℝ} (hs : 1 ≤ s) (z : Grid ι) (he : realPoint z = s • x) :
    extent z ≤ (1+‖x‖)*s := by
  unfold extent
  rw [he,norm_smul_of_nonneg (zero_le_one.trans hs)]
  linarith only [hs]

namespace Gap
variable (δ : Gap ι)

def region : Set (Point ι) := {x | 0 < δ.val x}

omit [Fintype ι] in
theorem region_open : IsOpen δ.region := isOpen_lt continuous_const δ.continuous

theorem window (hb : 2 ≤ b) (hx : x ∈ δ.region) :
    ∃ r a M : ℝ, 0 < r ∧ 0 < a ∧ 0 < M ∧ ∀ n (z : Grid ι), dist (site b n z) x < r →
      a*(b:ℝ)^n ≤ δ.val (realPoint z) ∧ extent z ≤ M*(b:ℝ)^n := by
  have hp : 0 < δ.val x := hx
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff.mp
    (δ.continuous.continuousAt.eventually (eventually_gt_nhds (half_lt_self hp)))
  refine ⟨r,δ.val x/2,1+r+‖x‖,hr,half_pos hp,by positivity,?_⟩
  intro n z hz
  have hv := realPoint_site hb n z
  have hh := one_le_pow₀ (n := n) (base_one hb).le
  constructor
  · rw [hv,δ.scale _ (pow_pos (base_pos hb) n),mul_comm]
    exact mul_le_mul_of_nonneg_left (hu hz).le (zero_le_one.trans hh)
  refine (extent_of_scale hh _ hv).trans (mul_le_mul_of_nonneg_right ?_
    (zero_le_one.trans hh))
  rw [dist_eq_norm] at hz
  linarith only [hz,norm_le_norm_sub_add (site b n z) x]

end Gap
end UniqueCFT.Rigidity.Profile
end
