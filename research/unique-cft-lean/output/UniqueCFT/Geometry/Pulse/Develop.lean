module

public import UniqueCFT.Geometry.Pulse.Plane
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
Causal development of a horizontal window. The points causally related
to one spacetime point on the time-zero plane form a closed Euclidean
ball. Disjoint windows therefore have spacelike separated developments.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter
open scoped Topology

open Wedge Metric
open scoped Pointwise

variable {p q : Point} {z : ℂ} {U V : Set ℂ}


/-- The time coordinate in the null-coordinate convention. -/
def time (p : Point) : ℝ := (p.2.2 - p.1) / 2

/-- Orthogonal projection onto the plane at time zero. -/
def position (p : Point) : ℂ := ⟨p.2.1, (p.1 + p.2.2) / 2⟩

/-- Projection along a fixed null ray to the plane at time zero. -/
def foot (p : Point) : ℂ := ⟨p.2.1, p.2.2⟩

def shadow (p : Point) : Set ℂ := closedBall (position p) |time p|

/-- All causal rays through a point of the development meet the window. -/
def develop (U : Set ℂ) : Set Point := {p | shadow p ⊆ U}

@[fun_prop] theorem continuous_time : Continuous time := by unfold time; fun_prop

@[fun_prop] theorem continuous_position : Continuous position := by
  have he : position = fun p : Point => (p.2.1 : ℂ) + (((p.1 + p.2.2) / 2 : ℝ) : ℂ) * Complex.I :=
    funext fun p => (Complex.re_add_im (position p)).symm
  rw [he]
  fun_prop

theorem spacelike_dist (p q : Point) :
    spacelike p q ↔ |time p - time q| < dist (position p) (position q) := by
  rw [← sq_lt_sq₀ (abs_nonneg _) dist_nonneg, sq_abs, dist_eq_norm, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, position, time, spacelike]
  constructor <;> intro h <;> linarith only [h]

@[simp] theorem position_plane (z : ℂ) : position (plane z) = z := by
  apply Complex.ext <;> simp [position, plane]

@[simp] theorem time_plane (z : ℂ) : time (plane z) = 0 := by simp [time, plane]

theorem mem_shadow : z ∈ shadow p ↔ ¬spacelike p (plane z) := by
  rw [spacelike_dist, time_plane, position_plane, sub_zero, not_lt, shadow,
    mem_closedBall, dist_comm]

theorem foot_mem (p : Point) : foot p ∈ shadow p := by
  rw [mem_shadow]
  simp [spacelike, plane, foot]

theorem develop_mono (h : U ⊆ V) : develop U ⊆ develop V :=
  fun _ hp => Subset.trans hp h

theorem plane_develop (U : Set ℂ) : plane ⁻¹' develop U = U := by
  ext z
  simp [develop, shadow]

theorem mem_develop : p ∈ develop U ↔
    ∀ z ∈ closedBall (0 : ℂ) 1, position p + time p • z ∈ U := by
  constructor
  · intro hp z hz
    apply hp
    rw [shadow, mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    rw [mem_closedBall, dist_zero_right] at hz
    exact mul_le_of_le_one_right (abs_nonneg _) hz
  · intro hp z hz
    have h : z - position p ∈ time p • closedBall (0 : ℂ) 1 := by
      rw [smul_unitClosedBall, Real.norm_eq_abs, mem_closedBall, dist_zero_right, ← dist_eq_norm]
      exact hz
    obtain ⟨v, hv, he⟩ := h
    simpa only [he, add_sub_cancel] using hp v hv

theorem isOpen_develop (h : IsOpen U) : IsOpen (develop U) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  change ∀ᶠ q in 𝓝 p, q ∈ develop U
  simp_rw [mem_develop] at hp ⊢
  apply (isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
  intro z hz
  have hf : Continuous (fun y : Point × ℂ => position y.1 + time y.1 • y.2) := by fun_prop
  exact (h.preimage hf).eventually_mem (hp z hz)

theorem spacelike_develop (hd : Disjoint U V) (hp : p ∈ develop U) (hq : q ∈ develop V) :
    spacelike p q := by
  rw [spacelike_dist]
  have h : Disjoint (shadow p) (shadow q) := hd.mono hp hq
  exact (abs_sub _ _).trans_lt
    ((disjoint_closedBall_closedBall_iff (abs_nonneg _) (abs_nonneg _)).mp h)

/-- A closed light-cone section cannot leave the window without meeting
the zero set of a defining continuous function. -/
theorem develop_of_positive {F : ℂ → ℝ} (hc : Continuous F)
    (hp : 0 < F (foot p)) (hb : ∀ z, F z = 0 → spacelike p (plane z)) :
    p ∈ develop {z | 0 < F z} := by
  intro z hz
  by_contra hn
  have hx : F z ≤ 0 := not_lt.mp hn
  have h : IsPreconnected (shadow p) := (convex_closedBall _ _).isPreconnected
  obtain ⟨v, hv, he⟩ := h.intermediate_value hz (foot_mem p) hc.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hx, hp.le⟩)
  exact (mem_shadow.mp hv) (hb _ he)


/-- Both null projections belong to the window. Hence every component
is bounded by the original Euclidean radius. -/
theorem norm_le_of_mem_develop (hp : p ∈ develop U) {R : ℝ} (hu : ∀ z ∈ U, ‖z‖ ≤ R) :
    ‖p‖ ≤ R := by
  let z : ℂ := ⟨p.2.1, p.1⟩
  have hz : z ∈ shadow p := by
    rw [mem_shadow]
    simp [z, spacelike, plane]
  have h₁ := hu _ (hp hz)
  have h₂ := hu _ (hp (foot_mem p))
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
  exact ⟨(Complex.abs_im_le_norm z).trans h₁, (Complex.abs_re_le_norm z).trans h₁,
    (Complex.abs_im_le_norm (foot p)).trans h₂⟩

theorem bounded_develop (h : Bornology.IsBounded U) : Bornology.IsBounded (develop U) := by
  obtain ⟨R, hR⟩ := h.exists_norm_le
  exact isBounded_iff_forall_norm_le.mpr ⟨R, fun _ hp => norm_le_of_mem_develop hp hR⟩

/-- Translating the planar coordinates moves the entire development
by the corresponding horizontal translation in spacetime. -/
theorem develop_move (x : ℝ) (U : Set ℂ) :
    develop {z : ℂ | z - ↑x ∈ U} = move x 0 0 '' develop U := by
  have he (p : Point) : move x 0 0 p ∈ develop {z : ℂ | z - ↑x ∈ U} ↔ p ∈ develop U := by
    have ht (z : ℂ) : move x 0 0 (plane z) = plane (z + ↑x) := by simp [move, plane]
    constructor
    · intro h z hz
      have hm : z + ↑x ∈ shadow (move x 0 0 p) := by
        rw [mem_shadow, ← ht z, move_spacelike]
        exact mem_shadow.mp hz
      simpa only [mem_ofPred_eq, add_sub_cancel_right] using h hm
    · intro h z hz
      apply h
      rw [mem_shadow, ← move_spacelike x 0 0, ht, sub_add_cancel]
      exact mem_shadow.mp hz
  refine Subset.antisymm ?_ (image_subset_iff.mpr fun p hp => (he p).mpr hp)
  intro p hp
  have hm : move x 0 0 (move (-x) 0 0 p) = p := by rw [move_comp]; simp [move_zero]
  exact ⟨_, (he _).mp (by rw [hm]; exact hp), hm⟩

end UniqueCFT.Geometry.Pulse
end
