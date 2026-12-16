module

public import UniqueCFT.Entropy.Inner.Polygon.Root
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometric inclusions for a cap shared by a short tube and a larger
body. The one-sided infinite continuation is recovered by finite rooted
conditioning, with no assumption about infinite-volume complements. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

/-- Continue a region indefinitely to the left. -/
def leftReach (A : Set ℂ) := {z : ℂ | ∃ t : ℝ, t ≤ 0 ∧ z - (t : ℂ) ∈ A}

variable {S : Finset Site → ℝ} {M r l v θ : ℝ} {A : Set ℂ}

theorem isOpen_leftReach (ha : IsOpen A) : IsOpen (leftReach A) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨t, ht, hz⟩
  have he := (ha.preimage (continuous_id.sub (continuous_const (y := (t:ℂ))))).mem_nhds hz
  exact mem_of_superset he fun _ hx => ⟨t, ht, hx⟩

theorem subset_leftReach (A : Set ℂ) : A ⊆ leftReach A :=
  fun _ hx => ⟨0, le_rfl, by simpa using hx⟩

theorem tube_subset_leftReach (hr : 0 < r) (hl : 0 ≤ l) (hv : 0 ≤ v)
    (ha : tube r (-l) 0 ⊆ A) : tube r (-(v*r)) 0 ⊆ leftReach A := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := (mem_tube_iff_exists (neg_nonpos.mpr (mul_nonneg hv hr.le))).mp hz
  refine ⟨t, ht.2, ha ?_⟩
  have hh : z - (t : ℂ) ∈ tube r 0 0 := by
    rw [tube_singleton, Complex.ofReal_zero, mem_ball, dist_zero_right]
    exact hz
  exact tube_mono (neg_nonpos.mpr hl) le_rfl r hh

theorem capProfile_rootCost (h : StripEntropy S M) (hr : 0 < r)
    (hθ : θ ∈ Ioo 0 π) (v : ℝ) :
    capProfile S r v θ = 2 * (r^2 * sin θ *
      (rootMean S r - rootCost S (tube r (-(v*r)) 0) (capPoint r 0 θ))) := by
  rw [rootCost_tube h.submod h.site hr hθ]
  rfl

theorem fullProfile_le (h : StripEntropy S M) (hr : 0 < r) (hl : 0 ≤ l)
    (ha : IsOpen A) (ht : tube r (-l) 0 ⊆ A) (hθ : θ ∈ Ioo 0 π) :
    fullProfile S r θ ≤ 2 * (r^2 * sin θ *
      (rootMean S r - rootCost S (leftReach A) (capPoint r 0 θ))) := by
  unfold fullProfile fullCharge
  refine mul_le_mul_of_nonneg_left (ciSup_le fun n => ?_) zero_le_two
  rw [capCharge, capDrop, ← rootCost_tube h.submod h.site hr hθ]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (rootCost_antitone h.submod h.site (window_tube _ _ _).measurable
      (isOpen_leftReach ha).measurableSet
      (tube_subset_leftReach hr hl (Nat.cast_nonneg n) ht) _) _)
    (mul_nonneg (sq_nonneg _) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)

/-- The horizontal deficit detected on this part of the leading edge. -/
def edgeDensity (S : Finset Site → ℝ) (r : ℝ) (A : Set ℂ) (θ : ℝ) :=
  r^2 * sin θ * (rootCost S A (capPoint r 0 θ) - rootCost S (leftReach A) (capPoint r 0 θ))

/-- Excess conditioning of the larger body over the short tube. -/
def seamDensity (S : Finset Site → ℝ) (r l : ℝ) (A : Set ℂ) (θ : ℝ) :=
  r^2 * (rootCost S (tube r (-l) 0) (capPoint r 0 θ) - rootCost S A (capPoint r 0 θ))

theorem edgeDensity_nonneg (h : StripEntropy S M) (ha : IsOpen A)
    (hθ : θ ∈ Ioo 0 π) (r : ℝ) : 0 ≤ edgeDensity S r A θ :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
    (sub_nonneg.mpr (rootCost_antitone h.submod h.site ha.measurableSet
      (isOpen_leftReach ha).measurableSet (subset_leftReach A) _))

theorem seamDensity_nonneg (h : StripEntropy S M) (ha : IsOpen A)
    (ht : tube r (-l) 0 ⊆ A) (θ : ℝ) : 0 ≤ seamDensity S r l A θ :=
  mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (rootCost_antitone h.submod h.site (window_tube _ _ _).measurable ha.measurableSet ht _))

theorem residual_pointwise (h : StripEntropy S M) (hr : 0 < r) (hl : 0 ≤ l)
    (hv : l ≤ v*r) (ha : IsOpen A) (ht : tube r (-l) 0 ⊆ A)
    {σ : ℝ} (hθ : θ ∈ Ioo 0 π) (hσ : θ ≤ σ) :
    fullProfile S r θ - capProfile S r v θ ≤
      2 * edgeDensity S r A θ + 2 * σ * seamDensity S r l A θ := by
  have hm := rootCost_antitone h.submod h.site (window_tube _ _ _).measurable
    (window_tube _ _ _).measurable (tube_mono (neg_le_neg hv) (le_refl (0:ℝ)) r)
    (capPoint r 0 θ)
  have hn := mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sq_nonneg r) (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).le)
  have hu := mul_le_mul_of_nonneg_right ((sin_le hθ.1.le).trans hσ)
    (seamDensity_nonneg h ha ht θ)
  rw [capProfile_rootCost h hr hθ]
  unfold edgeDensity seamDensity at *
  linarith only [fullProfile_le h hr hl ha ht hθ, hn, hu]

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
