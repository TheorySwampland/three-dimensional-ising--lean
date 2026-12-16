module

public import UniqueCFT.Selection.PotentialRadius
import Mathlib.Tactic.Linarith

/-! A comparison theorem formulated entirely in terms of readings at
two absolute log-radii. The only derivative bounds beyond the moving
table controls are the one-sided log-radius slice estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Filter Set
open scoped Topology

/-- Tables indexed by the aperture number, before the selection of time
windows. -/
def radiusTables (α a b : ℝ) (F : ℕ → ℝ × ℝ → ℝ) (i : ℕ) : ℝ → ℝ :=
  radiusTable α a b (F i)

/-- The slice estimate is needed only on unit windows whose center
has a bounded derivative. Large derivative spikes away from these
windows are unrestricted. -/
def QuietSlices (α a b : ℝ) (F : ℕ → ℝ × ℝ → ℝ) (T : ℕ → ℕ) (r : ℕ → ℝ) : Prop :=
  ∀ᶠ i in atTop, ∀ u : ℝ, (T i : ℝ) + 1 ≤ u → deriv (radiusTables α a b F i) u ≤ 1 →
    ∀ s ∈ Icc (-1 : ℝ) 1, ∃ G J : ℝ × ℝ → ℝ,
      SquareSlope (radiusAverage α (F i) (u + s)) G J a b (r i)

variable {α a b A B : ℝ} {φ : ℝ → ℝ} {χ : ℝ × ℝ → ℝ}
  {F : ℕ → ℝ × ℝ → ℝ} {P : ℕ × ℕ → ℝ × ℝ → ℝ}
  {T L k : ℕ → ℕ} {e t r D R : ℕ → ℝ}

/-- In any selected quiet window, the absolute logarithmic representation
satisfies all the conditions of a measured label window. -/
theorem PotentialControl.radius_windows
    (hM : PotentialControl (radiusTables α a b F) T L e)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence (radiusTables α a b F) T L k t)
    (hα : 0 < α) (hf : ∀ᶠ i in atTop, RadiusData α a b (F i))
    (hg : QuietSlices α a b F T r) :
    ∀ᶠ j in atTop, LabelWindow α a b (r (k j)) volume (fun u => u - t j)
      (F (k j) ∘ logRadii) (radiusTables α a b F (k j)) (t j) := by
  unfold QuietSlices at hg
  filter_upwards [hk.eventually hM.slope, hk.eventually hM.pos, ht.late,
    hk.eventually hf, hk.eventually hg, ht.small.eventually (gt_mem_nhds zero_lt_one)]
      with j hs hL hl hi hi' hsmall
  have hL' : (1 : ℝ) ≤ L (k j) := by exact_mod_cast hL
  have htime (s : ℝ) (h : s ∈ Icc (-1 : ℝ) 1) : (T (k j) : ℝ) ≤ t j + s := by
    linarith only [hl, hL', h.1]
  exact hi.window hα (fun s h => hs.diff _ (htime s h))
    (hi' _ (by linarith only [hl, hL']) hsmall.le)

/-- Replace a moving-aperture table by a fixed physical reading. The
reading may depend on both the fixed aperture and the observation time. -/
theorem ApertureControl.radius_test
    (h : ApertureControl (radiusTables α a b F) T L D R)
    (hM : PotentialControl (radiusTables α a b F) T L e)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence (radiusTables α a b F) T L k t)
    (hφ : TimeTest φ) (hχ : LabelTest χ a b B)
    (hα : 0 < α) (hA : 0 ≤ A) (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ᶠ i in atTop, RadiusData α a b (F i))
    (hg : QuietSlices α a b F T r)
    (hp : ∀ᶠ ij in iteratedTail, Measurable (P ij) ∧
      ∀ᵐ z ∂radiusLaw a b,
        |P ij (logRadii z) - F (k ij.2) (logRadii z)| ≤
          A * (F ij.1 (logRadii z) - F (k ij.2) (logRadii z))) :
    Tendsto (fun ij => radiusTest a b φ χ (P ij) (t ij.2) -
      endpointSample (radiusTables α a b F) k t ij) iteratedTail (𝓝 0) := by
  refine h.measurement (ν := fun _ => (volume : Measure ℝ))
    (ξ := fun j u => u - t j) (H := fun j => F (k j) ∘ logRadii)
    (K := fun ij => F ij.1 ∘ logRadii) (P := fun ij => P ij ∘ logRadii)
    hM hk ht hφ hχ hα hA (hr.comp hk) (hM.radius_windows hk ht hα hf hg) ?_
  have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) iteratedTail atTop :=
    tendsto_fst.mono_left curry_le_prod
  filter_upwards [hfst.eventually hf, hp] with ij hi hi'
  exact ⟨hi.center hα _, hi'.1.comp measurable_logRadii, hi'.2⟩

end UniqueCFT.Selection
end
