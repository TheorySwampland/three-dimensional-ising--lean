module

public import UniqueCFT.Entropy.Loop.ForceRay
public import UniqueCFT.Entropy.Loop.ForceGraph
import Mathlib.Tactic.Linarith

/-! The same two rounded wings in coordinates where the outside rays
are horizontal. Each outer moment is dominated by the single downward
step of the same total height. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Filter MeasureTheory TwoSided

def depth (R r β : ℝ) := (R + r) * (1 - cos β)

/-- Sagitta at horizontal distance x from a horizontal tangent. -/
def drop (s x : ℝ) := s - √(s ^ 2 - x ^ 2)

/-- Piecewise pair of circular arcs joining two horizontal rays. -/
def level (R r β x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ R * sin β then drop R x
  else if x ≤ (R + r) * sin β then depth R r β - drop r ((R + r) * sin β - x)
  else depth R r β

def parallel (R r β : ℝ) : Set ℂ := {z | z.im < -level R r β z.re}

def outer (S : Finset Site → ℝ) (n : ℕ) (R r β x : ℝ) :=
  sample S n (parallel R r β) (-(x : ℂ))

def outerMoment (S : Finset Site → ℝ) (n : ℕ) (R r β : ℝ) :=
  ∫ x in Ioi (0 : ℝ), x * outer S n R r β x

variable {R r β x : ℝ}

theorem depth_range (hR : 0 < R) (hr : 0 < r) (hβ : 0 < β) (hβ' : β ≤ π / 2) :
    depth R r β ∈ Ioc 0 (R + r) := by
  have h : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith, hβ'⟩
  have h' : cos β < 1 := by
    have ht := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 π from ⟨le_rfl, pi_pos.le⟩)
      (show β ∈ Icc 0 π from ⟨hβ.le, by linarith⟩) hβ
    simpa only [cos_zero] using ht
  exact ⟨mul_pos (add_pos hR hr) (sub_pos.mpr h'),
    mul_le_of_le_one_right (add_pos hR hr).le (sub_le_self _ h)⟩

theorem drop_range (hR : 0 < R) (hx : x ∈ Icc 0 (R * sin β)) :
    drop R x ∈ Icc 0 (R * (1 - cos β)) := by
  have hs : x ^ 2 ≤ (R * sin β) ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
  have ha : (R * cos β) ^ 2 ≤ R ^ 2 - x ^ 2 := by
    nlinarith only [hs, congrArg (fun u : ℝ => R ^ 2 * u) (sin_sq_add_cos_sq β)]
  have hl : R * cos β ≤ √(R ^ 2 - x ^ 2) := by
    apply (le_abs_self _).trans
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ha
  have hu : √(R ^ 2 - x ^ 2) ≤ R := Real.sqrt_le_iff.mpr ⟨hR.le, sub_le_self _ (sq_nonneg _)⟩
  unfold drop
  exact ⟨by linarith only [hu], by linarith only [hl]⟩

theorem level_range (hR : 0 < R) (hr : 0 < r) (x β : ℝ) :
    level R r β x ∈ Icc 0 (depth R r β) := by
  have hc := sub_nonneg.mpr (cos_le_one β)
  have hd : 0 ≤ depth R r β := mul_nonneg (add_pos hR hr).le hc
  unfold level
  split_ifs with hx h₁ h₂
  · exact ⟨le_rfl,hd⟩
  · have ha := drop_range hR (β := β) ⟨(lt_of_not_ge hx).le,h₁⟩
    exact ⟨ha.1, ha.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hr.le) hc)⟩
  · have ha := drop_range hr (β := β) (x := (R + r) * sin β - x)
      ⟨sub_nonneg.mpr h₂, by linarith only [h₁]⟩
    exact ⟨sub_nonneg.mpr (ha.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hR.le) hc)), sub_le_self _ ha.1⟩
  · exact ⟨hd,le_rfl⟩

theorem parallel_measurableSet (R r β : ℝ) : MeasurableSet (parallel R r β) := by
  have hm : Measurable (level R r β) := by
    unfold level drop
    apply Measurable.ite (measurableSet_le measurable_id' measurable_const) measurable_const
    apply Measurable.ite (measurableSet_le measurable_id' measurable_const)
    · fun_prop
    apply Measurable.ite (measurableSet_le measurable_id' measurable_const)
    · fun_prop
    exact measurable_const
  exact measurableSet_lt Complex.measurable_im (hm.comp Complex.measurable_re).neg

theorem step_parallel (hR : 0 < R) (hr : 0 < r) (β : ℝ) :
    Step.region (depth R r β) ⊆ parallel R r β := by
  intro z hz
  change z.im < -level R r β z.re
  rcases hz with h | h
  · exact h.trans_le (neg_le_neg (level_range hR hr _ _).2)
  · rw [level, ite_eq_left (le_of_lt h.1), neg_zero]
    exact h.2

variable {S : Finset Site → ℝ} {M : ℝ}

theorem outer_nonneg (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (hR : 0 < R) (hr : 0 < r) (β x : ℝ) : 0 ≤ outer S n R r β x := by
  rw [← sample_flat hb n]
  apply integral_mono (integrable_value hb n measurable_flat 0)
    (integrable_value hb n (parallel_measurableSet R r β) (-(x : ℂ)))
  intro p
  apply read_antitone hs
  intro i hi
  change (0 + rotation p.2 (embed i)).im < 0
  have hu : (-(x : ℂ) + rotation p.2 (embed i)).im < 0 :=
    lt_of_lt_of_le hi (neg_nonpos.mpr (level_range hR hr _ _).1)
  simpa using hu

theorem outer_le (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (hR : 0 < R) (hr : 0 < r) (β x : ℝ) :
    outer S n R r β x ≤ Step.ray S n (depth R r β) x :=
  sample_antitone hs hb n (Step.measurable_region _) (parallel_measurableSet _ _ _)
    (step_parallel hR hr β) _

theorem outerMoment_le (hs : Submodular S) (hb : SiteBound S M) (n : ℕ)
    (hR : 0 < R) (hr : 0 < r) (β : ℝ) :
    outerMoment S n R r β ≤ Step.moment S n (depth R r β) := by
  have hd : 0 ≤ depth R r β := mul_nonneg (add_pos hR hr).le (sub_nonneg.mpr (cos_le_one β))
  have hi := Step.ray_integrable hb n hd
  have hm : Measurable (outer S n R r β) :=
    measurable_sample S n (D := fun _ : ℝ => parallel R r β)
      (measurable_snd (parallel_measurableSet _ _ _)) Complex.measurable_ofReal.neg
  have he : (fun x => x * outer S n R r β x) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun x => x * Step.ray S n (depth R r β) x) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx =>
      mul_le_mul_of_nonneg_left (outer_le hs hb n hR hr β x) (le_of_lt hx)
  apply integral_mono_ae _ hi he
  refine hi.mono' (measurable_id'.mul hm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, he] with x hx h
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt hx)
    (outer_nonneg hs hb n hR hr β x))]
  exact h

end UniqueCFT.Entropy.Sweep.Shoulder
end
