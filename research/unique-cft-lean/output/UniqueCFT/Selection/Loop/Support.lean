module

public import UniqueCFT.Selection.Loop.RelabelLaw

/-! Choose a common smooth physical test near the equal-radii contact.
Both the original and the relabeled densities stay inside the log
square, including the small displacement of the central time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Real MeasureTheory Set Filter
open scoped Topology ENNReal

namespace Loop

theorem valid_near {a b : ℝ} (ha : a < 0) (hb : 0 < b) : valid a b ∈ 𝓝 (log 3,0) := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  have ht : ContinuousAt innerLabels (log 3,0) := by
    unfold innerLabels
    exact continuousAt_snd.prodMk
      (((continuousAt_fst.rexp.sub continuousAt_snd.rexp).div_const 2).log
        (by norm_num [exp_log]))
  have he : innerLabels (log 3,0) = (0,0) := by norm_num [innerLabels, exp_log]
  have hu : box a b ∈ 𝓝 (innerLabels (log 3,0)) := by
    rw [he]
    exact prod_mem_nhds (Icc_mem_nhds ha hb) (Icc_mem_nhds ha hb)
  exact inter_mem ((isOpen_lt continuous_snd continuous_fst).mem_nhds hl) (ht.preimage_mem_nhds hu)

end Loop

namespace AngularProbe

open Loop

/-- Smooth local test with a single bump for both the time and the
two labels. The last bound is in physical units. -/
structure Centered {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]
    (Q : AngularProbe P Ω) : Prop where
  localRadii : Q.localRadii
  innerSupport : Q.innerSupport
  bump : Q.χ = labelBump P.a P.b (log 3) 0 Q.φ
  outer : ∀ x, Q.φ (x-log 3) ≠ 0 → x ∈ Icc P.a P.b
  inner : ∀ x, Q.φ (x-0) ≠ 0 → x ∈ Icc P.a P.b
  unit : ∀ u, Q.φ u ≠ 0 → exp u ∈ Icc (23/24) (25/24)

theorem exists_centered (P : AngularProfile) (ha : P.a < 0) (hb : log 3 < P.b) :
    ∃ Q : AngularProbe P ℝ, Q.Centered := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨ε,hε,hbox⟩ := Metric.mem_nhds_iff.mp
    (inter_mem LoopRange.neighborhood (valid_near ha (hl.trans hb)))
  have he : exp ⁻¹' Icc (23/24) (25/24) ∈ 𝓝 (0:ℝ) :=
    continuous_exp.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨ξ,hξ,hunit⟩ := Metric.mem_nhds_iff.mp he
  let δ := min (ε/4) (min (min (-P.a) (P.b - log 3)) ξ)
  have hd : 0 < δ :=
    lt_min (by positivity) (lt_min (lt_min (neg_pos.mpr ha) (sub_pos.mpr hb)) hξ)
  have h₁ : δ ≤ ε/4 := min_le_left _ _
  have ht : δ ≤ min (-P.a) (P.b - log 3) := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ -P.a := ht.trans (min_le_left _ _)
  have h₃ : δ ≤ P.b - log 3 := ht.trans (min_le_right _ _)
  have h₄ : δ ≤ ξ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨φ,B,hφ,_,hs⟩ := PhysicalDensity.exists_local hd
    (show log 3 ∈ Icc (P.a+δ) (P.b-δ) from ⟨by linarith,by linarith⟩)
    (show (0:ℝ) ∈ Icc (P.a+δ) (P.b-δ) from ⟨by linarith,by linarith⟩)
  let χ := labelBump P.a P.b (log 3) 0 φ
  have hm (u : ℝ) (hu : φ u ≠ 0) : u ∈ Ioo (-δ) δ :=
    hs (subset_tsupport φ (Function.mem_support.mpr hu))
  have hv (z : ℝ × ℝ) (hz : χ z ≠ 0) (v : ℝ) (ht : v ∈ Ioo (-δ) δ) :
      (v + z.1, v + z.2) ∈ {p | LoopRange p} ∩ valid P.a P.b := by
    have hx := hm _ (right_ne_zero_of_mul (left_ne_zero_of_mul hz))
    have hy := hm _ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))
    apply hbox
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    constructor <;> apply abs_lt.mpr <;> constructor <;>
      linarith only [h₁,hε,hx.1,hx.2,hy.1,hy.2,ht.1,ht.2]
  let Q : AngularProbe P ℝ := ⟨uniformLabel (1/4) (1/3), uniformLabel.probability (by norm_num),
    id, (Icc (1/4 : ℝ) (1/3)).indicator (fun _ => 12), 12, AngleWindow.uniform, φ,χ,B,hφ⟩
  refine ⟨Q, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · intro t
    filter_upwards [hφ.support t] with z hz
    have hu := (hv z.1 hz.1 _ (hm _ hz.2)).1
    change LoopRange (z.2 + z.1.1 - t, z.2 + z.1.2 - t)
    rw [add_sub_right_comm, add_sub_right_comm z.2]
    exact hu
  · unfold innerSupport labelLaw
    apply (ae_withDensity_iff hφ.label.measurable.ennreal_ofReal).mpr
    filter_upwards with z hz
    have hn : χ z ≠ 0 := (ENNReal.ofReal_pos.mp (pos_of_ne_zero hz)).ne'
    simpa only [zero_add] using (hv z hn 0 ⟨neg_neg_of_pos hd,hd⟩).2
  · intro x hx
    obtain ⟨hl',hu⟩ := hm _ hx
    constructor <;> linarith
  · intro x hx
    obtain ⟨hl',hu⟩ := hm _ hx
    constructor <;> linarith
  · intro u hu
    apply hunit
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (abs_lt.mpr (hm _ hu)) h₄

theorem exists_supported (P : AngularProfile) (ha : P.a < 0) (hb : log 3 < P.b) :
    ∃ Q : AngularProbe P ℝ, Q.localRadii ∧ Q.innerSupport := by
  obtain ⟨Q,hQ⟩ := exists_centered P ha hb
  exact ⟨Q,hQ.localRadii,hQ.innerSupport⟩

end AngularProbe
end UniqueCFT.Selection
end
