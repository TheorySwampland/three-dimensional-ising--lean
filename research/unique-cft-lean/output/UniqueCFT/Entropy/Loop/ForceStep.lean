module

public import UniqueCFT.Entropy.Loop.ForceFrame
import Mathlib.Tactic.Linarith

/-! Convergence of the actual finite circular observations. The root
and the conditioning set are fixed here, without any regularity of
the boundary beyond measurability. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.TwoSided

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M : ℝ} {A B : Set ℂ}

theorem measurable_at (S : Finset Site → ℝ) (n : ℕ) (ha : MeasurableSet A) (z : ℂ) :
    Measurable (value S n A z) :=
  measurable_value S n (D := fun _ : Frame => A) (f := fun _ => z)
    (measurable_snd ha) measurable_const measurable_id'

theorem integrable_value (hb : SiteBound S M) (n : ℕ) (ha : MeasurableSet A) (z : ℂ) :
    Integrable (value S n A z) frameLaw :=
  Integrable.of_bound (measurable_at S n ha z).aestronglyMeasurable M
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact read_bound hb _ _)

theorem sample_bound (hb : SiteBound S M) (n : ℕ) (A : Set ℂ) (z : ℂ) :
    |sample S n A z| ≤ M := by
  have hi := norm_integral_le_of_norm_le (μ := frameLaw)
    (f := value S n A z) (integrable_const M)
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact read_bound hb _ _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem sample_antitone (hs : Submodular S) (hb : SiteBound S M)
    (n : ℕ) (ha : MeasurableSet A) (hb' : MeasurableSet B) (h : A ⊆ B) (z : ℂ) :
    sample S n B z ≤ sample S n A z :=
  integral_mono (integrable_value hb n hb' z) (integrable_value hb n ha z)
    fun _ => read_antitone hs (fun _ hi => h hi) _

theorem tendsto_sample (hs : Submodular S) (hb : SiteBound S M) (ha : MeasurableSet A) (z : ℂ) :
    Tendsto (fun n => sample S n A z) atTop (𝓝 (pressure S A z)) := by
  have ht : ∀ᵐ p ∂frameLaw, Tendsto (fun n => value S n A z p) atTop
      (𝓝 (score S (condition A z p.2))) := by
    have hm : ∀ᵐ p ∂frameLaw, ‖p.1‖ < 1 :=
      Measure.quasiMeasurePreserving_fst.ae centerLaw_mem
    filter_upwards [hm] with p hp
    exact (tendsto_score hs hb (condition A z p.2)).comp (circleWindow_exhaust hp)
  have hi := tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => (measurable_at S n ha z).aestronglyMeasurable)
    (integrable_const M) (fun _ => Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact read_bound hb _ _) ht
  rw [frameLaw, integral_fun_snd (fun a => score S (condition A z a)), probReal_univ,
    one_smul] at hi
  exact hi

end UniqueCFT.Entropy.Sweep.TwoSided

/-! A single downward step. Its vertical contribution is a compact
integral; only the unweighted wall contribution is passed to the
limit. No limiting argument exchanges an infinite first moment. -/

namespace UniqueCFT.Entropy.Sweep.Step

open Set MeasureTheory Filter TwoSided
open scoped Topology

/-- Region below a single downward step of height d. -/
def region (d : ℝ) : Set ℂ := {z | z.im < -d ∨ (z.re < 0 ∧ z.im < 0)}

theorem measurable_region (d : ℝ) : MeasurableSet (region d) :=
  (measurableSet_lt Complex.measurable_im measurable_const).union
    ((measurableSet_lt Complex.measurable_re measurable_const).inter
      (measurableSet_lt Complex.measurable_im measurable_const))

theorem antitone_region : Antitone region := by
  intro d e h z hz
  exact hz.imp_left (fun hu => hu.trans_le (neg_le_neg h))

/-- Horizontal ray pressure in the circular window. -/
def ray (S : Finset Site → ℝ) (n : ℕ) (d x : ℝ) : ℝ :=
  sample S n (region d) (-(x : ℂ))

/-- Total moment on one horizontal ray, measured from the wall. -/
def moment (S : Finset Site → ℝ) (n : ℕ) (d : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), x * ray S n d x

/-- The two ends of the vertical wall are paired about the midpoint. -/
def wall (P : Set ℂ → ℂ → ℝ) (d : ℝ) : ℝ :=
  ∫ y in Ioc 0 (d / 2), (d - 2 * y) * P (region d) (-(y : ℂ) * Complex.I)

def cost (S : Finset Site → ℝ) (τ d : ℝ) := d * τ - wall (pressure S) d

variable {S : Finset Site → ℝ} {M : ℝ}

theorem ray_mono (hs : Submodular S) (hb : SiteBound S M) (n : ℕ) (x : ℝ) :
    Monotone (fun d => ray S n d x) := by
  intro d e h
  exact sample_antitone hs hb n (measurable_region _) (measurable_region _) (antitone_region h) _

theorem moment_mono (hs : Submodular S) (hb : SiteBound S M) (n : ℕ) {d e : ℝ}
    (h : d ≤ e) (hi : IntegrableOn (fun x => x * ray S n d x) (Ioi 0))
    (hj : IntegrableOn (fun x => x * ray S n e x) (Ioi 0)) :
    moment S n d ≤ moment S n e := by
  apply integral_mono_ae hi hj
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_le_mul_of_nonneg_left (ray_mono hs hb n x h) (le_of_lt hx)

theorem tendsto_wall (hs : Submodular S) (hb : SiteBound S M) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun n => wall (sample S n) d) atTop (𝓝 (wall (pressure S) d)) := by
  have hm (n : ℕ) : Measurable (fun y : ℝ =>
      sample S n (region d) (-(y : ℂ) * Complex.I)) :=
    measurable_sample S n (D := fun _ : ℝ => region d)
      (measurable_snd (measurable_region d)) (Complex.measurable_ofReal.neg.mul_const _)
  unfold wall
  apply tendsto_integral_of_dominated_convergence (fun _ => d * M)
  · intro n
    exact ((measurable_const.sub (measurable_const.mul measurable_id')).mul
      (hm n)).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    have h₁ : 0 < y := hy.1
    have h₂ : y ≤ d / 2 := hy.2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ d - 2 * y)]
    exact mul_le_mul (by linarith) (sample_bound hb n _ _) (abs_nonneg _) hd.le
  · exact Eventually.of_forall fun y => (tendsto_sample hs hb (measurable_region d)
      (-(y : ℂ) * Complex.I)).const_mul _

end UniqueCFT.Entropy.Sweep.Step
end
