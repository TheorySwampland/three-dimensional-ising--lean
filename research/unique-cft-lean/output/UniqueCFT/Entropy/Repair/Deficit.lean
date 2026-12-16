module

public import UniqueCFT.Entropy.Repair.Sample
public import UniqueCFT.Entropy.Repair.Motion
public import UniqueCFT.Geometry.ArcInside

/-! Each signed pressure deficit is the drop relative to the whole
tangent disk after orienting the observation by its curvature sign.
The formula is exact and the drop is pointwise nonnegative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep Set Metric

variable {S : Finset Site → ℝ} {N s M R r a : ℝ} {g : CapGraph} {p u : Plane}

def side (A : Set ℂ) (s : ℝ) := if 0 < s then A else Aᶜ

theorem deficit_eq (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (g : CapGraph) (N s : ℝ) (z : Plane) :
    (field hm g N).deficit s z = N ^ 2 * |s| * (rootMean S (N * |s|) -
      TwoSided.pressure S (side g.body s) (asComplex (N • z))) := by
  simp only [RepairField.deficit, field, scaledPressure]
  by_cases ht : 0 < s
  · rw [side, ite_eq_left ht, TwoSided.finite_pressure hs hm he (window_body g), abs_of_pos ht]
    ring
  rw [side, ite_eq_right ht, TwoSided.pressure_compl, TwoSided.finite_pressure hs hm he (window_body g),
    abs_of_nonpos (le_of_not_gt ht)]
  ring

theorem scaled_distance (p u : Plane) (N s θ : ℝ) :
    dist (asComplex (N • circleArc p u s θ))
      (asComplex (N • p - (N*s) • u)) = |N*s| := by
  have he : N • circleArc p u s θ - (N • p - (N*s) • u) = (N*s) • normal θ := by
    rw [circleArc, ← scale_end, arcEnd, smul_sub]
    abel
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq, he, square_smul, square_normal,
    mul_one, sq_abs]

theorem deficit_nonneg (hs : Submodular S) (hm : SiteBound S M) (he : ExteriorDecay S)
    (hn : 0 < N) (h : Supports g.body (N • p) u (N*s)) (θ : ℝ) :
    0 ≤ (field hm g N).deficit s (circleArc p u s θ) := by
  rw [deficit_eq hs hm he]
  apply mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  apply sub_nonneg.mpr
  have ht : MeasurableSet (side g.body s) := by
    unfold side
    split
    · exact g.measurable_body
    exact g.measurable_body.compl
  have hu : ball (asComplex (N • p - (N*s) • u)) |N*s| ⊆ side g.body s := by
    simpa only [Supports, side, mul_pos_iff_of_pos_left hn] using h
  have hq := TwoSided.pressure_antitone hs hm measurableSet_ball ht hu
    (asComplex (N • circleArc p u s θ))
  rwa [TwoSided.pressure_disk hs hm he (scaled_distance p u N s θ), abs_mul,
    abs_of_pos hn] at hq

theorem scaled_reanchor (N : ℝ) {A : Set ℂ} (h : Supports A (N • p) u (N*s)) (v : Plane) :
    Supports A (N • arcEnd p u v s) v (N*s) := by
  rw [← scale_end]
  exact h.reanchor v

end UniqueCFT.Entropy.Repair
end
