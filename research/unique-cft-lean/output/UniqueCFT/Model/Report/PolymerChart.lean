module

public import UniqueCFT.Model.Report.TrialLimit

/-! The real cluster of any uniformly bounded complex trial family
fitting the microscopic formulas is an analytic extension. The
identification on actual inputs and the derivative on the full
strong space are proved independently. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter Set Metric QFTModel.Ising3D
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}

namespace Radial.Step

theorem physical_trial_limit (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
    {u : Space P.menu.A} (hu : u ∈ B.domain) (b : Site → P.menu.A) :
    Tendsto (fun j : ℕ => D.trial (8*j) b u) atTop (𝓝 (read w b (B.step u))) := by
  have hd (k : ℕ) : dist (D.trial k b u) (read w b (B.step u)) ≤ P.price k := by
    let f := fun z : Space P.menu.A × Space P.menu.A =>
      dist (D.trial k b z.1) (read w b z.2)
    have hc : Continuous f :=
      ((continuous_iff_continuousAt.mpr fun v => (D.trial_analytic k b v).continuousAt).comp
        continuous_fst).dist ((read w b).continuous.comp continuous_snd)
    change f (u,B.step u) ≤ P.price k
    refine closure_bound (A := Samples P n w a D.slot D.parameter) hc ?_ (u,B.step u)
      ((B.graph _ _).mpr ⟨hu,rfl⟩)
    intro z hz
    obtain ⟨_,W,Y,h,rfl⟩ := D.sample_is_realized z hz
    simpa only [f,Allowed.read_radial] using h.trial_dist k b
  obtain ⟨C,_,hc⟩ := P.all_prices
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ (3/4)^8) (by norm_num)).const_mul C
  rw [mul_zero] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun j => ?_) ht)
  rw [← pow_mul]
  exact (hd _).trans (hc _)

end Radial.Step

namespace Polymer.RealSpace.Fit

variable {r s C δ τ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x : RealSpace P.menu.A r} {Q : ℕ → Space P.menu.A r → Space P.menu.A s}
    {hr : w.value < r} {hs : r < s} (h : Fit D hr hs x Q δ C τ)

include h

theorem value_limit (B : Radial.BlockMap P n w a D.slot D.parameter)
    {y : RealSpace P.menu.A r} (hy : y ∈ ball x δ) (hu : embedding a w hr y ∈ B.domain)
    (b : Site → P.menu.A) :
    Tendsto (fun j => read r b (trial hs.le (Q j) y)) atTop
      (𝓝 (Radial.read w b (B.step (embedding a w hr y)))) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h.nonneg h.lt).const_mul C
  rw [mul_zero] at ht
  refine (D.physical_trial_limit B hu b).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  filter_upwards [h.error] with j hj
  simpa only [Real.dist_eq,radial_read,abs_sub_comm] using hj y hy b

theorem agree (B : Radial.BlockMap P n w a D.slot D.parameter)
    {y z : RealSpace P.menu.A r} (hy : y ∈ ball x δ) (hu : embedding a w hr y ∈ B.domain)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (hz : Tendsto (fun j => trial hs.le (Q j) y) U (𝓝 z)) :
    embedding a w hr z = B.step (embedding a w hr y) := by
  have he (b : Site → P.menu.A) :
      read r b z = Radial.read w b (B.step (embedding a w hr y)) :=
    tendsto_nhds_unique (((read r b).continuous.tendsto z).comp hz)
      ((h.value_limit B hy hu b).mono_left hU)
  apply lp.ext
  funext k u
  rw [embedding_apply,Radial.layer_read (B.target hu)]
  simp only [he]

theorem chart (B : Radial.BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1)
    {K : Set (RealSpace P.menu.A r)} (hk : IsCompact K)
    (hcover : B.domain ∪ B.step '' B.domain ⊆ embedding a w hr '' K)
    (hx : x ∈ K) (hu : embedding a w hr x ∈ B.domain) :
    Nonempty (Radial.AnalyticChart D B (embedding a w hr x)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht := mem_ball_self (x := x) h.radius
  obtain ⟨R,hR,hv,hd,hc⟩ := cluster_ball U hs h.analytic h.bound
  refine ⟨Radial.AnalyticChart.of_raw (embedding_injective a w hr) hk
    (fun _ hy => hcover (.inl hy)) hx hu (rotate P a)
    (embedding_rotate P a w hr) (hR x ht) (hc x ht)
    (fun v => h.intertwine B hn hw hu hU (hd x ht v)) ?_⟩
  filter_upwards [ball_mem_nhds x h.radius] with y hy _ hy'
  have he := h.agree B hy hy' hU (hv y hy)
  obtain ⟨z,hz,he'⟩ := hcover (.inr (mem_image_of_mem _ hy'))
  have hz' := embedding_injective a w hr (he'.trans he.symm)
  exact ⟨hz' ▸ hz,he⟩

end Polymer.RealSpace.Fit
end UniqueCFT.Report
end
