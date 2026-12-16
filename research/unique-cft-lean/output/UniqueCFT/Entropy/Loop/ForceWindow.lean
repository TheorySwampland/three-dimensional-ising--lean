module

public import UniqueCFT.Entropy.Loop.Force
public import UniqueCFT.Entropy.Loop.ForceHalf
import Mathlib.Tactic.Linarith

/-! The finite horizontal readings have support at heights at most
twice the observation radius. This is purely geometric and applies
to unequal angles as well. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Filter Set MeasureTheory TwoSided Real
open scoped Topology

def windowLeft (S : Finset Site → ℝ) (n : ℕ) (R β r γ y : ℝ) :=
  sample S n (left R β) (-point R β y) - sample S n (joint R β r γ) (-point R β y)

def windowRight (S : Finset Site → ℝ) (n : ℕ) (R β r γ y : ℝ) :=
  sample S n (joint R β r γ) (point r γ y) - sample S n (right r γ) (point r γ y)

variable {S : Finset Site → ℝ} {M R β r γ y : ℝ} {n : ℕ}

theorem face_im (s θ y : ℝ) : (point s θ y).im = y := by simp [point]

theorem windowLeft_nonneg (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (R β r γ y : ℝ) : 0 ≤ windowLeft S n R β r γ y :=
  sub_nonneg.mpr (sample_antitone hs hb n (left_measurableSet _ _)
    (joint_measurableSet _ _ _ _) (left_joint _ _ _ _) _)

theorem windowRight_nonneg (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (R β r γ y : ℝ) : 0 ≤ windowRight S n R β r γ y :=
  sub_nonneg.mpr (sample_antitone hs hb n (joint_measurableSet _ _ _ _)
    (right_measurableSet _ _) (joint_right _ _ _ _) _)

theorem windowLeft_zero (S : Finset Site → ℝ) (R β r γ : ℝ)
    (hy : 2 * (n : ℝ) < y) : windowLeft S n R β r γ y = 0 := by
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  have hm : ∀ᵐ p ∂frameLaw, ‖p.1‖ < 1 :=
    Measure.quasiMeasurePreserving_fst.ae centerLaw_mem
  filter_upwards [hm] with p hp
  apply read_congr
  intro i hi _
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right fun ha => by
    have hu := (Complex.im_le_norm (rotation p.2 (embed i))).trans
      ((LinearIsometryEquiv.norm_map _ _).le.trans (circleWindow_radius hp hi))
    have hz : 0 ≤ (-point R β y + rotation p.2 (embed i)).im := ha.1
    rw [Complex.add_im, Complex.neg_im, face_im] at hz
    linarith only [hy, hu, hz]⟩

theorem windowRight_zero (S : Finset Site → ℝ) (R β r γ : ℝ)
    (hy : 2 * (n : ℝ) < y) : windowRight S n R β r γ y = 0 := by
  apply sub_eq_zero.mpr
  apply integral_congr_ae
  have hm : ∀ᵐ p ∂frameLaw, ‖p.1‖ < 1 :=
    Measure.quasiMeasurePreserving_fst.ae centerLaw_mem
  filter_upwards [hm] with p hp
  apply read_congr
  intro i hi _
  refine ⟨fun h => joint_right R β r γ h, fun h => Or.inr (h.resolve_left ?_)⟩
  intro ha
  have hu := (Complex.abs_im_le_norm (rotation p.2 (embed i))).trans
    ((LinearIsometryEquiv.norm_map _ _).le.trans (circleWindow_radius hp hi))
  change (point r γ y + rotation p.2 (embed i)).im < 0 at ha
  rw [Complex.add_im, face_im] at ha
  linarith only [hy, (abs_le.mp hu).1, ha]

private theorem integrable_difference (hb : SiteBound S M) {D E : Set ℂ}
    (hD : MeasurableSet D) (hE : MeasurableSet E) {f : ℝ → ℂ} (hf : Measurable f)
    (hz : ∀ y, 2 * (n : ℝ) < y → sample S n D (f y) - sample S n E (f y) = 0) :
    IntegrableOn (fun y => sample S n D (f y) - sample S n E (f y)) (Ioi 0) := by
  let g := fun y => sample S n D (f y) - sample S n E (f y)
  have hm : Measurable g :=
    (measurable_sample S n (D := fun _ => D) (measurable_snd hD) hf).sub
      (measurable_sample S n (D := fun _ => E) (measurable_snd hE) hf)
  have hi : IntegrableOn g (Ioc 0 (2 * (n : ℝ))) := by
    refine Integrable.of_bound hm.aestronglyMeasurable (M + M) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    exact (_root_.abs_sub _ _).trans (add_le_add (sample_bound hb _ _ _) (sample_bound hb _ _ _))
  have hu : IntegrableOn g (Ioi (2 * (n : ℝ))) := by
    apply (integrable_zero _ _ _).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (hz y hy).symm
  exact (hi.union hu).mono_set (fun y hy => by
    rcases le_or_gt y (2 * (n : ℝ)) with h | h
    · exact Or.inl ⟨hy,h⟩
    · exact Or.inr h)

theorem integrable_windowLeft (hb : SiteBound S M) (n : ℕ) (R β r γ : ℝ) :
    IntegrableOn (windowLeft S n R β r γ) (Ioi 0) :=
  integrable_difference hb (n := n) (left_measurableSet R β) (joint_measurableSet R β r γ)
    (measurable_point measurable_const measurable_const measurable_id').neg
    (fun _ => windowLeft_zero _ _ _ _ _)

theorem integrable_windowRight (hb : SiteBound S M) (n : ℕ) (R β r γ : ℝ) :
    IntegrableOn (windowRight S n R β r γ) (Ioi 0) :=
  integrable_difference hb (n := n) (joint_measurableSet R β r γ) (right_measurableSet r γ)
    (measurable_point measurable_const measurable_const measurable_id')
    (fun _ => windowRight_zero _ _ _ _ _)

theorem tendsto_windowLeft (hs : Submodular S) (hb : SiteBound S M) (R β r γ y : ℝ) :
    Tendsto (fun n => windowLeft S n R β r γ y) atTop (𝓝 (fromLeft S R β r γ y)) :=
  (tendsto_sample hs hb (left_measurableSet _ _) _).sub
    (tendsto_sample hs hb (joint_measurableSet _ _ _ _) _)

theorem tendsto_windowRight (hs : Submodular S) (hb : SiteBound S M) (R β r γ y : ℝ) :
    Tendsto (fun n => windowRight S n R β r γ y) atTop (𝓝 (fromRight S R β r γ y)) :=
  (tendsto_sample hs hb (joint_measurableSet _ _ _ _) _).sub
    (tendsto_sample hs hb (right_measurableSet _ _) _)

end UniqueCFT.Entropy.Sweep.Shoulder
end
