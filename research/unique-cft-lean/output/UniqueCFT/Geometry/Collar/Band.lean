module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two separated guard arcs in a thin annulus. The angular taper
makes the conditioning region strictly contractible while keeping the
two residual wings separated at every radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric

structure Valid (s r t η : ℝ) : Prop where
  inner : 0 < s
  thick : s < r
  width : 0 < η
  low : -1 < t-η
  high : t+η < 1

def dir (z : ℂ) : ℝ := z.re / ‖z‖

def shell (s r : ℝ) : Set ℂ := ball (0:ℂ) r \ ball 0 s

def edge (s r t η : ℝ) (z : ℂ) : ℝ :=
  max s (min r (s + (r-s)*(2-2*|dir z-t|/η)))

def base (s r t η : ℝ) : Set ℂ := {z | ‖z‖ < edge s r t η z}

def guard (s r t η : ℝ) (i : Bool) : Set ℂ :=
  {z ∈ shell s r | z ∈ base s r t η ∧ if i then 0 < z.im else z.im < 0}

def wing (s r t η : ℝ) (i : Bool) : Set ℂ :=
  {z ∈ shell s r | z ∉ base s r t η ∧ if i then t < dir z else dir z < t}

def openWing (s r t η : ℝ) (i : Bool) : Set ℂ :=
  {z ∈ ball (0:ℂ) r | edge s r t η z < ‖z‖ ∧ if i then t < dir z else dir z < t}

variable {z : ℂ} {s r t η : ℝ}

theorem mem_shell : z ∈ shell s r ↔ ‖z‖ < r ∧ s ≤ ‖z‖ := by
  simp only [shell,mem_sdiff,mem_ball,dist_zero_right,not_lt]

theorem guard_subset (i : Bool) : guard s r t η i ⊆ shell s r := fun _ h => h.1
theorem wing_subset (i : Bool) : wing s r t η i ⊆ shell s r := fun _ h => h.1

theorem guards : Disjoint (guard s r t η true) (guard s r t η false) :=
  disjoint_left.mpr fun z hx hy =>
    (show 0 < z.im from hx.2.2).not_ge (show z.im < 0 from hy.2.2).le

theorem wings : Disjoint (wing s r t η true) (wing s r t η false) :=
  disjoint_left.mpr fun _ hx hy =>
    (show t < _ from hx.2.2).not_ge (show _ < t from hy.2.2).le

theorem guard_wing (i j : Bool) : Disjoint (guard s r t η i) (wing s r t η j) :=
  disjoint_left.mpr fun _ hx hy => hy.2.1 hx.2.1

theorem openWing_subset (i : Bool) : openWing s r t η i ⊆ wing s r t η i := by
  rintro z ⟨hr,hz,hi⟩
  exact ⟨mem_shell.mpr ⟨by simpa only [mem_ball,dist_zero_right] using hr,
    (le_max_left _ _).trans hz.le⟩,hz.asymm,hi⟩

theorem inner_le (s r t η : ℝ) (z : ℂ) : s ≤ edge s r t η z := le_max_left _ _

theorem ball_base (s r t η : ℝ) : ball (0:ℂ) s ⊆ base s r t η := by
  intro z hz
  rw [mem_ball,dist_zero_right] at hz
  exact hz.trans_le (inner_le _ _ _ _ _)

namespace Valid

variable (h : Valid s r t η)

include h

theorem pos : 0 < r := h.inner.trans h.thick

theorem edge_le (z : ℂ) : edge s r t η z ≤ r :=
  max_le h.thick.le (min_le_left _ _)

theorem base_ball : base s r t η ⊆ ball (0:ℂ) r := by
  intro z hz
  rw [mem_ball,dist_zero_right]
  exact lt_of_lt_of_le hz (h.edge_le z)

theorem clipped (h₀ : η ≤ |dir z-t|) : edge s r t η z = s := by
  have hp : 2 ≤ 2*|dir z-t|/η := (le_div_iff₀ h.width).mpr
    (mul_le_mul_of_nonneg_left h₀ two_pos.le)
  exact max_eq_left ((min_le_right _ _).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr h.thick.le) (sub_nonpos.mpr hp))))

theorem full (h₀ : |dir z-t| ≤ η/2) : edge s r t η z = r := by
  have hp : 2*|dir z-t|/η ≤ 1 := (div_le_iff₀ h.width).mpr (by linarith)
  have hh : r ≤ s + (r-s)*(2-2*|dir z-t|/η) := by
    linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 2-2*|dir z-t|/η by linarith)
      (sub_nonneg.mpr h.thick.le)]
  exact le_antisymm (h.edge_le _) (le_max_of_le_right (le_min le_rfl hh))

theorem guard_dir {i : Bool} (hz : z ∈ guard s r t η i) :
    dir z ∈ Ioo (t-η) (t+η) := by
  have hn : |dir z-t| < η := by
    by_contra! hh
    have he : ‖z‖ < edge s r t η z := hz.2.1
    rw [h.clipped hh] at he
    exact he.not_ge (mem_shell.mp hz.1).2
  exact ⟨by linarith [(abs_lt.mp hn).1],by linarith [(abs_lt.mp hn).2]⟩

theorem wing_dir {i : Bool} (hz : z ∈ wing s r t η i) :
    if i then t+η/2 < dir z else dir z < t-η/2 := by
  have hn : η/2 < |dir z-t| := by
    by_contra! hh
    exact hz.2.1 (show ‖z‖ < edge s r t η z by rw [h.full hh]; exact (mem_shell.mp hz.1).1)
  have he := hz.2.2
  cases i
  · change dir z < t at he
    rw [abs_of_neg (sub_neg.mpr he)] at hn
    change dir z < t-η/2
    linarith
  change t < dir z at he
  rw [abs_of_pos (sub_pos.mpr he)] at hn
  change t+η/2 < dir z
  linarith

theorem target (hz : z ∈ shell s r) (ht : t+η < dir z) :
    z ∈ wing s r t η true := by
  refine ⟨hz,?_,show t < dir z by linarith [h.width]⟩
  change ¬ ‖z‖ < edge s r t η z
  rw [h.clipped (le_trans (by linarith : η ≤ dir z-t) (le_abs_self _))]
  exact not_lt.mpr (mem_shell.mp hz).2

end Valid
end UniqueCFT.Geometry.Collar.Band
end
