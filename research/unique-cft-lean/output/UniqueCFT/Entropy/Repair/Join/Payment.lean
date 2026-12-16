module

public import UniqueCFT.Entropy.Repair.Join.Measurable
public import UniqueCFT.Entropy.Repair.Join.Range
import Mathlib.Tactic.Linarith

/-! The fixed-aperture cost of each join as a measurable function of
the total radius, active radius and local contact angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Link

open Geometry Sweep Set MeasureTheory Filter Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {S : Finset Site → ℝ} {M : ℝ} (j : Link)

theorem observed_total {s : X → ℝ} (hs : Observed μ s) :
    Observed μ (fun x => j.total (s x)) := by
  unfold total
  cases j.role <;> first | exact hs | exact (Observed.const _ 2).mul hs

theorem observed_signed {R r : X → ℝ} (hR : Observed μ R) (hr : Observed μ r) :
    Observed μ (fun x => j.signed (R x) (r x)) := by
  unfold signed
  cases j.role <;> first | exact hr | exact hR.neg

theorem observed_cost (hm : SiteBound S M) {R r N β : X → ℝ}
    (hn : Observed μ N) (hR : Observed μ R) (hr : Observed μ r)
    (hb : Observed μ β) (a : ℝ) :
    Observed μ (fun x => j.cost S (N x) (R x) (r x) a (β x)) := by
  apply (Observed.const _ a).mul
  apply (j.observed_total (hR.add hr)).mul
  simp only [mismatch,sq]
  apply ((hn.mul hn).mul (j.observed_signed hR hr).absolute).mul
  apply hb.half.window
  · exact j.difference_measurable S (hn.measurable.comp measurable_fst)
      (hR.measurable.comp measurable_fst) (hr.measurable.comp measurable_fst)
      (hb.measurable.comp measurable_fst) measurable_snd a
  have hp : 0 ≤ M := (abs_nonneg _).trans (hm 0 ∅)
  refine ⟨M+M,add_nonneg hp hp,.of_forall fun x φ => ?_⟩
  rw [abs_abs]
  exact (abs_sub _ _).trans (add_le_add (TwoSided.pressure_bound hm _ _)
    (TwoSided.pressure_bound hm _ _))

theorem observed_chart :
    Observed (volume.restrict range) (fun z : ℝ × ℝ => (j.chart z.1 z.2).1) ∧
    Observed (volume.restrict range) (fun z : ℝ × ℝ => (j.chart z.1 z.2).2) := by
  have hh := ae_restrict_mem (μ := volume) measurable_range
  have hs : Observed (volume.restrict range) Prod.fst :=
    ⟨measurable_fst,6,hh.mono (fun _ hz => (abs_of_nonneg
      ((by norm_num : (0:ℝ) ≤ 1/2).trans hz.1.1)).trans_le hz.1.2)⟩
  have hr : Observed (volume.restrict range) Prod.snd :=
    ⟨measurable_snd,6,hh.mono (fun _ hz =>
      (abs_of_nonneg (contained hz).2.1).trans_le (contained hz).2.2)⟩
  unfold chart
  cases j.role
  · exact ⟨hs.sub hr,hr⟩
  · exact ⟨hr,hs.sub hr⟩
  · exact ⟨hr,hs.sub hr⟩

def payment (S : Finset Site → ℝ) (N a β : ℝ) :=
  range.indicator fun z => j.cost S N (j.chart z.1 z.2).1 (j.chart z.1 z.2).2 a β

theorem payment_measurable (hm : SiteBound S M) (N a β : ℝ) :
    Measurable (j.payment S N a β) :=
  (j.observed_cost hm (Observed.const _ N) j.observed_chart.1 j.observed_chart.2
    (Observed.const _ β) a).measurable.indicator measurable_range

theorem payment_integrable (hm : SiteBound S M) (N a β : ℝ) :
    Integrable (j.payment S N a β) :=
  IntegrableOn.integrable_indicator (j.observed_cost hm (Observed.const _ N)
    j.observed_chart.1 j.observed_chart.2 (Observed.const _ β) a).integrable measurable_range

theorem payment_nonneg (S : Finset Site → ℝ) (N : ℝ) {a : ℝ} (ha : 0 ≤ a) (β : ℝ)
    (z : ℝ × ℝ) : 0 ≤ j.payment S N a β z := by
  by_cases hz : z ∈ range
  · rw [payment,indicator_of_mem hz]
    obtain ⟨hR,hr,_⟩ := j.physical (s := z.1) (y := z.2) hz
    exact j.cost_nonneg S N (add_pos hR hr).le ha β
  rw [payment,indicator_of_notMem hz]

def slice (S : Finset Site → ℝ) (N a β s : ℝ) := ∫ r, j.payment S N a β (s,r)

theorem slice_eq (S : Finset Site → ℝ) (N a β s : ℝ) :
    j.slice S N a β s =
      ∫ r in Ioo (j.total s/8) (7*j.total s/8), j.payment S N a β (s,r) := by
  rw [slice,setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro y hy
  exact indicator_of_notMem (show (s,y) ∉ range from fun hz => hy (j.inside hz)) _

theorem slice_nonneg (S : Finset Site → ℝ) (N : ℝ) {a : ℝ} (ha : 0 ≤ a) (β s : ℝ) :
    0 ≤ j.slice S N a β s := integral_nonneg fun _ => j.payment_nonneg S N ha β _

theorem slice_integral (hm : SiteBound S M) (N a β : ℝ) :
    (∫ z, j.payment S N a β z) = ∫ s in Icc (1/2:ℝ) 6, j.slice S N a β s := by
  have hi : Integrable (j.payment S N a β) (volume.prod volume) := j.payment_integrable hm _ _ _
  have he (s : ℝ) (hs : s ∉ Icc (1/2:ℝ) 6) : j.slice S N a β s = 0 :=
    integral_eq_zero_of_ae (.of_forall fun _ =>
      indicator_of_notMem (show (s,_) ∉ range from fun hz => hs hz.1) _)
  change (∫ z, j.payment S N a β z ∂volume.prod volume) = _
  rw [integral_prod _ hi,setIntegral_eq_integral_of_forall_compl_eq_zero he]
  rfl

end UniqueCFT.Entropy.Repair.Join.Link
end
