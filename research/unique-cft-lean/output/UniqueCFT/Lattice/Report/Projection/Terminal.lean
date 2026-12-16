module

public import UniqueCFT.Lattice.Report.Projection.Chain
public import UniqueCFT.Lattice.Report.Projection.Erase

/-! When the fine support viewed at the penultimate scale has
radius at most one half, the observed reverse insertion is exactly
the insertion of the averaged fine reading in the final magnetic
units. This controls each translate separately, including translates
straddling a block boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection.Chain

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Lift Radial Null
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {μ : FieldLaw} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {u : Space P.menu.A} {Δ : ℝ} {K : Kernel P.menu.A}
    {S : Finset Site} {c : Point 2} {r : ℝ} {f : (Site → P.menu.A) → ℝ}
    (h : Chain D u μ Δ K)

theorem terminal (hf : Reads S f) (hs : Near S c r) (hr : 0 ≤ r)
    (k : ℕ) (hk : r/(n:ℝ)^k ≤ 1/2)
    {v : Lp ℝ 2 μ.toMeasure}
    (hv : v =ᵐ[μ.toMeasure] fun X =>
      Null.reading K a S f (((fine n D.positive Δ)^[k+1]) X)) :
    observe h.fixed w a (bracket w a (((D.reverse u)^[k+1]) f)) =
      value h.fixed w a v := by
  obtain ⟨T,G,ht,hg,hr',he⟩ := h.probes hf hs k
  let H := nextProbe D u K Δ T G
  have hH : Represents μ K a (((D.reverse u)^[k+1]) f) H := h.step hf k hr' hg
  have hv' : v =ᵐ[μ.toMeasure] base K a (touched D T) H := by
    filter_upwards [hv] with X hX
    dsimp only [H]
    rw [nextProbe_base D u K Δ hg.reads,he,hX,Function.iterate_succ_apply]
  obtain ⟨B,hf'⟩ := h.box hf k
  obtain ⟨M,hm⟩ := h.transfer.smooth
  have hd : Decay (w.value⁻¹^3) (B*M) (((D.reverse u)^[k+1]) f) := by
    rw [Function.iterate_succ_apply']
    exact hm hf'
  obtain ⟨R,_,hR,hL⟩ := h.fixed.support
  rcases Finset.eq_empty_or_nonempty (touched D T) with hz|⟨z,hz⟩
  · have hG := probe_next D u h.fixed h.buffer ht hg
    rw [hz] at hG hv'
    have hl := base_local K hL a hG (by simp)
    exact empty_value h.fixed w a (hd.boxBound w.cube_decay) hH hG.reads
      Metric.isBounded_ball (mem_lpMeas_iff_aestronglyMeasurable.mpr
        (hl.aestronglyMeasurable.congr hv'.symm)) hv'
  have hp : 0 ≤ r/(n:ℝ)^k := by positivity
  have hG := probe_last D u h.fixed h.buffer ht hp hk hg hz
  rw [touched_single D h.buffer ht hp hk hz] at hv'
  have hl := base_local K hL a hG (by
    intro j hj
    rw [Finset.mem_singleton.mp hj]
    exact Metric.ball_subset_ball hR.le)
  exact single_value h.fixed w a h.transfer.ratio hd w.cube_decay hH hG
    Metric.isBounded_ball (mem_lpMeas_iff_aestronglyMeasurable.mpr
      (hl.aestronglyMeasurable.congr hv'.symm)) hv'

end UniqueCFT.Report.Projection.Chain
end
