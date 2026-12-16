module

public import UniqueCFT.Entropy.SweepCover
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Circular disk sweeps of radius r with centers on the circle of radius
2r. Two three-quarter arcs cover the circle and their common region
consists of two opposite quarter sweeps. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Bornology
variable {r a b : ℝ} {z : ℂ}

/-- Closed quadrant of the circle of radius 2r, using signs a and b. -/
def quarter (r a b : ℝ) : Set ℂ :=
  {z | ‖z‖ = 2 * r ∧ 0 ≤ a * z.re ∧ 0 ≤ b * z.im}

/-- A three-quarter arc starting in a diagonal quadrant. -/
def arc (r a : ℝ) : Set ℂ :=
  quarter r a a ∪ quarter r (-a) a ∪ quarter r (-a) (-a)

def shortTube (r a : ℝ) := swept r (quarter r a a)
def longTube (r a : ℝ) := swept r (arc r a)

theorem quarter_subset (r a b : ℝ) : quarter r a b ⊆ sphere 0 (2*r) := by
  intro v hv
  rw [mem_sphere, dist_zero_right]
  exact hv.1

theorem arc_subset (r a : ℝ) : arc r a ⊆ sphere 0 (2*r) :=
  union_subset (union_subset (quarter_subset _ _ _) (quarter_subset _ _ _)) (quarter_subset _ _ _)

theorem window_shortTube (r a : ℝ) : Window (shortTube r a) :=
  window_swept _ (isBounded_sphere.subset (quarter_subset _ _ _))

theorem window_longTube (r a : ℝ) : Window (longTube r a) :=
  window_swept _ (isBounded_sphere.subset (arc_subset _ _))

theorem shortTube_subset_longTube (r a : ℝ) : shortTube r a ⊆ longTube r a :=
  swept_mono _ (subset_union_left.trans subset_union_left)

private def wedge (a b : ℝ) : Set ℂ :=
  {z | 0 ≤ a * z.re ∧ 0 ≤ b * z.im ∧ 0 < a * z.re + b * z.im}

private theorem wedge_convex (a b : ℝ) : Convex ℝ (wedge a b) := by
  let p := a • Complex.reLm
  let q := b • Complex.imLm
  exact ((convex_Ici (0 : ℝ)).linear_preimage p).inter
    (((convex_Ici (0 : ℝ)).linear_preimage q).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (p+q)))

private theorem wedge_ne_zero {x : ℂ} (hx : x ∈ wedge a b) : x ≠ 0 := by
  rintro rfl
  simpa using hx.2.2

/-- Radial projection of the convex quadrant with its apex removed. -/
theorem quarter_preconnected (hr : 0 < r) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsPreconnected (quarter r a b) := by
  let f : ℂ → ℂ := fun z => (2*r / ‖z‖) • z
  have hf : ContinuousOn f (wedge a b) := by
    exact (continuousOn_const.div continuousOn_id.norm
      (fun _ h => norm_ne_zero_iff.mpr (wedge_ne_zero h))).smul continuousOn_id
  have he : f '' wedge a b = quarter r a b := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hx' := norm_pos_iff.mpr (wedge_ne_zero hx)
      have hp := div_pos (show 0 < 2*r by linarith) hx'
      refine ⟨?_,?_,?_⟩
      · rw [show f x = (2*r / ‖x‖) • x from rfl, norm_smul, Real.norm_eq_abs,
          abs_of_pos hp, div_mul_cancel₀ _ hx'.ne']
      · rw [show f x = (2*r / ‖x‖) • x from rfl, Complex.smul_re, smul_eq_mul,
          mul_left_comm]
        exact mul_nonneg hp.le hx.1
      · rw [show f x = (2*r / ‖x‖) • x from rfl, Complex.smul_im, smul_eq_mul,
          mul_left_comm]
        exact mul_nonneg hp.le hx.2.1
    · rintro ⟨hz,hx,hy⟩
      have hp : 0 < 2*r := by linarith
      refine ⟨z,⟨hx,hy,?_⟩,?_⟩
      · by_contra! hn
        have h₁ := (mul_eq_zero.mp (show a * z.re = 0 by linarith)).resolve_left ha
        have h₂ := (mul_eq_zero.mp (show b * z.im = 0 by linarith)).resolve_left hb
        have h0 : z = 0 := Complex.ext h₁ h₂
        rw [h0, norm_zero] at hz
        exact hp.ne hz
      · simp only [f, hz, div_self hp.ne', one_smul]
  rw [← he]
  exact (wedge_convex a b).isPreconnected.image f hf

private theorem signed_radius (hr : 0 < r) (ha : |a| = 1) :
    |a * (2*r)| = 2*r ∧ 0 ≤ a * (a * (2*r)) := by
  rw [abs_mul, ha, one_mul, abs_of_pos (show 0 < 2*r by linarith), ← mul_assoc]
  exact ⟨rfl, mul_nonneg (mul_self_nonneg _) (by linarith)⟩

theorem real_mem_quarter (hr : 0 < r) (ha : |a| = 1) (b : ℝ) :
    ((a * (2*r) : ℝ) : ℂ) ∈ quarter r a b := by
  simpa only [quarter, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, le_refl, and_true] using signed_radius hr ha

theorem imag_mem_quarter (hr : 0 < r) (a : ℝ) (hb : |b| = 1) :
    ((b * (2*r) : ℝ) : ℂ) * Complex.I ∈ quarter r a b := by
  simpa [quarter, norm_mul] using signed_radius hr hb

theorem arc_preconnected (hr : 0 < r) (ha : |a| = 1) : IsPreconnected (arc r a) := by
  have hn : a ≠ 0 := fun h => by simp [h] at ha
  have ha' : |-a| = 1 := by rwa [abs_neg]
  exact IsPreconnected.union _ (Or.inr (real_mem_quarter hr ha' a))
    (real_mem_quarter hr ha' (-a))
    (IsPreconnected.union _ (imag_mem_quarter hr a ha) (imag_mem_quarter hr (-a) ha)
      (quarter_preconnected hr hn hn) (quarter_preconnected hr (neg_ne_zero.mpr hn) hn))
    (quarter_preconnected hr (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hn))

theorem arc_union (r : ℝ) : arc r 1 ∪ arc r (-1) = sphere 0 (2*r) := by
  refine Subset.antisymm (union_subset (arc_subset _ _) (arc_subset _ _)) ?_
  intro z hz
  rw [mem_sphere, dist_zero_right] at hz
  simp only [arc, quarter, mem_union, mem_ofPred_eq, hz, true_and, neg_neg, one_mul, neg_mul]
  rcases le_total 0 z.re with hx | hx <;> rcases le_total 0 z.im with hy | hy <;>
    grind

theorem swept_sphere (hr : 0 < r) :
    swept r (sphere 0 (2*r)) = ball 0 (3*r) \ closedBall 0 r := by
  ext z
  rw [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro hz
    obtain ⟨x,hx,hd⟩ := mem_swept.mp hz
    rw [mem_sphere] at hx
    have h1 := dist_triangle z x 0
    have h2 := dist_triangle_left x 0 z
    rw [dist_zero_right] at h1 h2
    rw [dist_zero_right] at hx
    simp only [dist_zero_right] at h1 h2
    constructor <;> linarith
  · rintro ⟨hz,hz'⟩
    refine mem_swept.mpr ⟨((2*r : ℝ) : ℂ) * direction z, ?_, ?_⟩
    · rw [mem_sphere, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    · rw [dist_eq_norm, show z - ((2*r : ℝ) : ℂ) * direction z =
          ((‖z‖ - 2*r : ℝ) : ℂ) * direction z by
            rw [Complex.ofReal_sub, sub_mul, norm_mul_direction],
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith

theorem longTube_union (hr : 0 < r) :
    longTube r 1 ∪ longTube r (-1) = ball 0 (3*r) \ closedBall 0 r := by
  rw [longTube, longTube, ← swept_union, arc_union, swept_sphere hr]

end UniqueCFT.Entropy.Sweep
end
