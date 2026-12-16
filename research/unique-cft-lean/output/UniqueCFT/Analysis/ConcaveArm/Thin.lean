module

public import UniqueCFT.Analysis.ConcaveArm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform control of thin arms. The shorter length supplies the small
factor needed before taking a difference quotient in the sweep size. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ConcaveArm

open Filter Set
open scoped Topology Asymptotics

variable {F : ℝ → ℝ} {c C s b h v w : ℝ}
    {ι : Type*} {l : Filter ι}

/-- A single length cutoff gives a small coefficient for every shorter pair,
independently of the aspect ratio of the arms. -/
theorem uniform_defect_le (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ s > 0, ∀ v ∈ Icc 0 s, ∀ w ∈ Icc 0 s,
      0 ≤ defect F v w ∧ defect F v w ≤ ε * min v w := by
  have hsmall := (modulus_tendsto hc).eventually (gt_mem_nhds hε)
  obtain ⟨s, hs, he⟩ := ((show ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x from
    self_mem_nhdsWithin).and hsmall).exists
  refine ⟨s, hs, fun v hv w hw => ⟨(defect_bounds hf h₀ hc hv.1 hw.1 hv.2 hw.2).1, ?_⟩⟩
  rw [mul_comm ε]
  exact (defect_le_min hf h₀ hc hv.1 hw.1 hv.2 hw.2).trans
    (mul_le_mul_of_nonneg_left he.le (le_min hv.1 hw.1))

/-- Uniform little-o form at all pairs of nonnegative lengths shrinking to zero. -/
theorem defect_isLittleO_min (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) {u v : ι → ℝ}
    (hu : Tendsto u l (𝓝[≥] 0)) (hv : Tendsto v l (𝓝[≥] 0)) :
    (fun i => defect F (u i) (v i)) =o[l] (fun i => min (u i) (v i)) := by
  apply Asymptotics.isLittleO_iff.mpr
  intro ε hε
  obtain ⟨s, hs, hb⟩ := uniform_defect_le hf h₀ hc hε
  obtain ⟨hu₀, hu'⟩ := tendsto_nhdsWithin_iff.mp hu
  obtain ⟨hv₀, hv'⟩ := tendsto_nhdsWithin_iff.mp hv
  filter_upwards [hu', hv', hu₀.eventually (gt_mem_nhds hs),
    hv₀.eventually (gt_mem_nhds hs)] with i hi hj hi' hj'
  obtain ⟨hn, he⟩ := hb (u i) ⟨hi, hi'.le⟩ (v i) ⟨hj, hj'.le⟩
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn,
    abs_of_nonneg (show 0 ≤ min (u i) (v i) from le_min hi hj)] using he

/-- Bounds for the thin-wing situation of the collar estimate. The original
arm lengths may be strictly smaller than their envelopes. -/
theorem thin_bounds (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hC : 0 < C) (hb : 0 < b)
    (hh : h ∈ Icc 0 1) (hv : v ∈ Icc 0 (C * h * b)) (hw : w ∈ Icc 0 (C * b)) :
    0 ≤ defect F v w ∧ defect F v w ≤ C * h * b * modulus F c (C * b) := by
  have hc' := mul_pos hC hb
  have hv' : v ≤ C * b := hv.2.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hh.2) hb.le)
  obtain ⟨hn, he⟩ := defect_bounds hf h₀ hc hv.1 hw.1 hv' hw.2
  exact ⟨hn, he.trans (mul_le_mul_of_nonneg_right hv.2 (modulus_nonneg hf hc hc'))⟩

/-- Both the square and the thin case admit the doubled-radius bound.
Taking h = 1 gives the square bound. -/
theorem thin_le_doubled (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hC : 0 < C) (hb : 0 < b)
    (hh : h ∈ Icc 0 1) (hv : v ∈ Icc 0 (C * h * b)) (hw : w ∈ Icc 0 (C * b)) :
    defect F v w ≤ C * h * b * modulus F c (2 * C * b) := by
  have hpos := mul_pos hC hb
  have hle : C * b ≤ 2 * C * b := by linarith
  refine (thin_bounds hf h₀ hc hC hb hh hv hw).2.trans ?_
  exact mul_le_mul_of_nonneg_left (modulus_monotone hf c hpos (hpos.trans_le hle) hle)
    (hv.1.trans hv.2)

/-- Dividing out the sweep size at fixed positive width leaves an upper
bound entirely independent of the sweep size. -/
theorem thin_quotient_bounds (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hC : 0 < C) (hb : 0 < b)
    (hh : h ∈ Ioc 0 1) (hv : v ∈ Icc 0 (C * h * b)) (hw : w ∈ Icc 0 (C * b)) :
    0 ≤ defect F v w / (h * b) ∧ defect F v w / (h * b) ≤ C * modulus F c (C * b) := by
  obtain ⟨hn, he⟩ := thin_bounds hf h₀ hc hC hb ⟨hh.1.le, hh.2⟩ hv hw
  have hp := mul_pos hh.1 hb
  refine ⟨div_nonneg hn hp.le, (div_le_iff₀ hp).mpr ?_⟩
  exact he.trans_eq (by ring)

/-- Joint limit with arbitrary positive sweep sizes at most one. No lower
bound on the ratio of the two lengths is needed. -/
theorem thin_quotient_tendsto (hf : ConcaveOn ℝ (Ici 0) F) (h₀ : F 0 = 0)
    (hc : HasDerivWithinAt F c (Ici 0) 0) (hC : 0 < C)
    {b h v w : ι → ℝ} (hb : Tendsto b l (𝓝[>] 0))
    (hh : ∀ᶠ i in l, h i ∈ Ioc 0 1)
    (hv : ∀ᶠ i in l, v i ∈ Icc 0 (C * h i * b i))
    (hw : ∀ᶠ i in l, w i ∈ Icc 0 (C * b i)) :
    Tendsto (fun i => defect F (v i) (w i) / (h i * b i)) l (𝓝 0) := by
  obtain ⟨hb₀, hb'⟩ := tendsto_nhdsWithin_iff.mp hb
  have hmul : Tendsto (fun i => C * b i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hb₀.const_mul C,
      hb'.mono fun _ hi => mul_pos hC hi⟩
  have ht : Tendsto (fun i => C * modulus F c (C * b i)) l (𝓝 0) := by
    simpa using ((modulus_tendsto hc).comp hmul).const_mul C
  have hbound := (hb'.and (hh.and (hv.and hw))).mono
    (fun i hi => thin_quotient_bounds hf h₀ hc hC hi.1 hi.2.1 hi.2.2.1 hi.2.2.2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (hbound.mono fun _ hi => hi.1) (hbound.mono fun _ hi => hi.2)

end UniqueCFT.ConcaveArm
end
