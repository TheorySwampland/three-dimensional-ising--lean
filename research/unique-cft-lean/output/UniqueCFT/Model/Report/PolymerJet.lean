module

public import UniqueCFT.Model.Report.PolymerChart
public import UniqueCFT.Model.Report.TrialJet
public import UniqueCFT.Model.Report.JetChart
public import UniqueCFT.Lattice.Report.Polymer.Jet

/-! Transferring all microscopic trial jets to a single raw germ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter Set Metric QFTModel.Ising3D
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Radial.Weight} {a : P.menu.A} {D : Radial.Step P n w a}

namespace Polymer.RealSpace.Fit

variable {r s C δ τ : ℝ} [Fact (1 < r)] [Fact (1 < s)]
    {x : RealSpace P.menu.A r} {Q : ℕ → Space P.menu.A r → Space P.menu.A s}
    {hr : w.value < r} {hs : r < s} (h : Fit D hr hs x Q δ C τ)

include h

theorem jet_chart (B : Radial.BlockMap P n w a D.slot D.parameter)
    (hn : 32 ≤ n) (hw : w.value^8*(3/4)<1)
    {K : Set (RealSpace P.menu.A r)} (hk : IsCompact K)
    (hcover : B.domain ∪ B.step '' B.domain ⊆ embedding a w hr '' K)
    (hx : x ∈ K) (hu : embedding a w hr x ∈ B.domain) :
    Nonempty (Radial.JetChart D B (embedding a w hr x)) := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht := mem_ball_self (x := x) h.radius
  obtain ⟨R,hR,hv,hd,hj,hc⟩ := cluster_ball_jet U hs h.analytic h.bound
  have he : ∀ᶠ y in 𝓝 x, y ∈ K → embedding a w hr y ∈ B.domain →
      R y ∈ K ∧ embedding a w hr (R y) = B.step (embedding a w hr y) := by
    filter_upwards [ball_mem_nhds x h.radius] with y hy _ hy'
    have ht' := h.agree B hy hy' hU (hv y hy)
    obtain ⟨z,hz,he'⟩ := hcover (.inr (mem_image_of_mem _ hy'))
    have hz' := embedding_injective a w hr (he'.trans ht'.symm)
    exact ⟨hz' ▸ hz,ht'⟩
  refine ⟨⟨Radial.AnalyticChart.of_raw (embedding_injective a w hr) hk
    (fun _ hy => hcover (.inl hy)) hx hu (rotate P a)
    (embedding_rotate P a w hr) (hR x ht) (hc x ht)
    (fun v => h.intertwine B hn hw hu hU (hd x ht v)) he,
      R,rotate P a,embedding_rotate P a w hr,rfl,hR x ht,U,hU,?_,?_⟩⟩
  intro k v b
  have ht' : Tendsto (fun j => read r b (iteratedFDeriv ℝ k (trial hs.le (Q j)) x v)) U
      (𝓝 (read r b (iteratedFDeriv ℝ k R x v))) :=
    ((read r b).continuous.tendsto _).comp (hj x ht k v)
  have hdiff := ht'.sub ((h.jet_gap k v b).mono_left hU)
  change Tendsto (fun j => iteratedFDeriv ℝ k (D.trial (8*j) b) (embedding a w hr x)
    (fun i => embedding a w hr (v i))) U (𝓝 (Radial.read w b (embedding a w hr (iteratedFDeriv ℝ k R x v))))
  rw [radial_read]
  simpa only [sub_sub_cancel,sub_zero] using hdiff
  intro u v h
  apply RealSpace.ext
  intro b
  have e : Radial.read w b (embedding a w hr u) = Radial.read w b (embedding a w hr v) := h b
  exact (radial_read a w hr u b).symm.trans (e.trans (radial_read a w hr v b))

end Polymer.RealSpace.Fit
end UniqueCFT.Report
end
