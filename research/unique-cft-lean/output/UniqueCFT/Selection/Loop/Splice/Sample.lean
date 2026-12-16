module

public import UniqueCFT.Selection.Loop.Splice.Density
public import UniqueCFT.Selection.Loop.Replacement
public import UniqueCFT.Entropy.Loop.Splice.Region
import Mathlib.Tactic.Linarith

/-! Relate a sample from the original loop experiment to the bounded
sum-radius region. The slice integral is jointly measurable in the
aperture and total radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop.Splice

open Real MeasureTheory Set Filter Geometry Entropy Entropy.Sweep AngularProbe
open Entropy.Sweep.Splice

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {S : Finset Site → ℝ} {M : ℝ}
    (Q : AngularProbe P Ω)

def angle (i : ℕ) (ω : Ω) := P.scale i * max (1/4) (min (1/3) (Q.β ω))

theorem angle_range (i : ℕ) (ω : Ω) :
    angle Q i ω ∈ Icc (P.scale i/4) (P.scale i) := by
  have hp := (P.admissible i).1
  have ht : angle Q i ω ≤ P.scale i/3 := (Q.cutoff_bound (i,0) (((0,0),0),ω)).2
  exact ⟨by
    unfold angle
    linarith only [mul_le_mul_of_nonneg_left
      (le_max_left (1/4:ℝ) (min (1/3) (Q.β ω))) hp.le],by linarith only [ht,hp]⟩

theorem angle_pos (i : ℕ) (ω : Ω) : 0 < angle Q i ω :=
  (Q.cutoff_bound (i,0) (((0,0),0),ω)).1

theorem angle_measurable (i : ℕ) : Measurable (angle Q i) :=
  measurable_const.mul (measurable_const.sup (measurable_const.inf Q.angle.sample))

def testLaw := (volume.restrict (Icc (1/2:ℝ) 6)).prod Q.μ

instance testLaw_finite : IsFiniteMeasure (testLaw Q) := by
  have := Q.probability
  unfold testLaw
  infer_instance

theorem testLaw_range : ∀ᵐ z ∂testLaw Q, z.1 ∈ Icc (1/2:ℝ) 6 := by
  have := Q.probability
  exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)

def cost (S : Finset Site → ℝ) (i : ℕ) (u : ℝ) (z : ℝ × Ω) :=
  slice S (exp u) (angle Q i z.2) z.1

private theorem zero_observed {X : Type*} [MeasurableSpace X] {f : X → ℝ}
    (h : Measurable f) : Observed 0 f := ⟨h,0,by simp⟩

theorem cost_measurable (hm : SiteBound S M) (i : ℕ) (u : ℝ) : Measurable (cost Q S i u) := by
  let F (p : (ℝ × Ω) × ℝ) := payment S (exp u) (angle Q i p.1.2) (p.1.1,p.2)
  have hx : Measurable (fun p : (ℝ × Ω) × ℝ => p.1.1) := measurable_fst.fst
  have hb : Measurable (fun p : (ℝ × Ω) × ℝ => angle Q i p.1.2) :=
    (angle_measurable Q i).comp measurable_fst.snd
  have ha : Measurable F := by
    have he := observed_loss hm (Observed.const 0 (exp u)) (zero_observed (hx.sub measurable_snd))
      (zero_observed measurable_snd) (zero_observed hb)
    have hh := he.measurable.indicator ((hx.prodMk measurable_snd) measurable_region)
    convert hh using 1
    funext p
    unfold F
    by_cases hp : (p.1.1,p.2) ∈ region
    · rw [indicator_of_mem (show p ∈ (fun q : (ℝ × Ω) × ℝ => (q.1.1,q.2)) ⁻¹' region from hp),
          payment,indicator_of_mem hp]
      rfl
    rw [indicator_of_notMem (show p ∉ (fun q : (ℝ × Ω) × ℝ => (q.1.1,q.2)) ⁻¹' region from hp),
        payment,indicator_of_notMem hp]
  exact ha.stronglyMeasurable.integral_prod_right.measurable

theorem cost_nonneg (S : Finset Site → ℝ) (i : ℕ) (u : ℝ) (z : ℝ × Ω) :
    0 ≤ cost Q S i u z := slice_nonneg S _ (angle_pos Q i z.2).le _

omit [MeasurableSpace Ω] in
theorem coordinates {u : ℝ} {z : Sample Ω} (h : LoopRange (centered u z.1)) :
    physical u z.1 = (innerRadius u z + capRadius u z,capRadius u z) := by
  rw [cap_eq h]
  rfl

omit [MeasurableSpace Ω] in
theorem mem_region {u : ℝ} {z : Sample Ω} (h : LoopRange (centered u z.1)) :
    physical u z.1 ∈ region := by
  rw [coordinates h]
  have hi := inner_pos u z
  have hc := cap_pos u z
  have hl := cap_small u z
  have hu := cap_large u z
  have hr : innerRadius u z ∈ Ioo (1/4:ℝ) 6 := h.2.1
  have hs : capRadius u z ∈ Ioo (1/4:ℝ) 6 := (cap_eq h).symm ▸ h.2.2.1
  have ht : innerRadius u z+2*capRadius u z ∈ Ioo (1/4:ℝ) 6 := by
    rw [cap_eq h,mul_div_cancel₀ _ two_ne_zero,add_sub_cancel]
    exact h.1
  simp only [region,mem_ofPred_eq,mem_Icc,mem_Ioo,add_sub_cancel_right]
  exact ⟨⟨by linarith only [hr.1,hs.1],by linarith only [ht.2,hc]⟩,
    ⟨by linarith only [hu,hc],by linarith only [hl,hi]⟩,hl⟩

end UniqueCFT.Selection.Loop.Splice
end
