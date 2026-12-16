module

public import UniqueCFT.Selection.Loop.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common smooth test with sufficiently narrow support to
absorb both the label displacement and the time displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Real MeasureTheory Set Filter Loop
open scoped Topology ENNReal

structure Tight {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω]
    (Q : AngularProbe P Ω) : Prop extends Centered Q where
  narrow : ∀ u, Q.φ u ≠ 0 → exp u ∈ Icc (191/192) (193/192)

theorem exists_tight (P : AngularProfile) (ha : P.a < 0) (hb : log 3 < P.b) :
    ∃ Q : AngularProbe P ℝ, Q.Tight := by
  have hl : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨ε,hε,hbox⟩ := Metric.mem_nhds_iff.mp
    (inter_mem LoopRange.neighborhood (valid_near ha (hl.trans hb)))
  have he : exp ⁻¹' Icc (191/192) (193/192) ∈ 𝓝 (0:ℝ) :=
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
  have hn (u : ℝ) (hu : φ u ≠ 0) : exp u ∈ Icc (191/192) (193/192) := by
    apply hunit
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (abs_lt.mpr (hm _ hu)) h₄
  refine ⟨Q,⟨?_, ?_, rfl, ?_, ?_, ?_⟩,hn⟩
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
    exact Icc_subset_Icc (by norm_num) (by norm_num) (hn u hu)

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}

theorem Tight.double {u v : ℝ} (h : Q.Tight) (hu : Q.φ u ≠ 0) (hv : Q.φ v ≠ 0) :
    exp (u+v) ∈ Icc (23/24) (25/24) := by
  rw [exp_add]
  have ha := h.narrow _ hu
  have hb := h.narrow _ hv
  exact ⟨le_trans (by norm_num) (mul_le_mul ha.1 hb.1 (by norm_num) (exp_pos _).le),
    (mul_le_mul ha.2 hb.2 (exp_pos _).le (by norm_num)).trans (by norm_num)⟩

theorem Tight.physical (h : Q.Tight) (t : ℝ) :
    ∀ᵐ z ∂testedRadii P.a P.b Q.φ Q.χ t,
      exp ((logRadii z).1-t) ∈ Icc (23/8:ℝ) (25/8) ∧
      exp ((logRadii z).2-t) ∈ Icc (23/24:ℝ) (25/24) := by
  filter_upwards [Q.physical.support t] with z hz
  rw [h.bump] at hz
  have hx := h.double hz.2 (right_ne_zero_of_mul (left_ne_zero_of_mul hz.1))
  have hy := h.double hz.2 (right_ne_zero_of_mul (right_ne_zero_of_mul hz.1))
  change exp (z.2+z.1.1-t) ∈ Icc (23/8:ℝ) (25/8) ∧
    exp (z.2+z.1.2-t) ∈ Icc (23/24:ℝ) (25/24)
  rw [show z.2+z.1.1-t = log 3 + (z.2-t+(z.1.1-log 3)) by ring,exp_add,
    exp_log (by norm_num : (0:ℝ)<3),show z.2+z.1.2-t = z.2-t+(z.1.2-0) by ring]
  exact ⟨⟨by linarith only [hx.1],by linarith only [hx.2]⟩,hy⟩

end UniqueCFT.Selection.AngularProbe
end
