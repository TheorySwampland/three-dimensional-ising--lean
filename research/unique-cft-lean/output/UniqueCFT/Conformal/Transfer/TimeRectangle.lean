module

public import UniqueCFT.Conformal.Modular.Locality.Translation
public import UniqueCFT.Conformal.Spectrum.Limit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Tactic.Linarith

/-! Uniqueness of scalar continuations in a right-hand open rectangle,
including values on the interior of its vertical left edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick.TimeWindow

open Complex Set Filter Diamond.Domain
open scoped InnerProductSpace Topology

def rectangle (d h : ℝ) := {z : ℂ | (0 < z.re ∧ z.re < h) ∧ |z.im| < d}
def edge (d h : ℝ) := {z : ℂ | (0 ≤ z.re ∧ z.re < h) ∧ |z.im| < d}

variable {d h c : ℝ}

theorem axis_continuous {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : TubeAxis H) {p : ℂ → ℂ} {g : ℂ → H} {s : Set ℂ}
    (hp : ContinuousOn p s) (hg : ContinuousOn g s)
    (hi : ∀ z ∈ s, 0 ≤ (p z).im) :
    ContinuousOn (fun z => A.act (p z) (g z)) s := by
  intro z hz
  refine A.tendsto_apply (hi z hz) ?_ (hg z hz)
  refine tendsto_nhdsWithin_iff.mpr ⟨hp z hz, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact hi w hw

theorem open_rectangle : IsOpen (rectangle d h) :=
  ((isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)).inter
    (isOpen_lt continuous_im.abs continuous_const)

theorem connected_rectangle : IsPreconnected (rectangle d h) := by
  simp only [rectangle, abs_lt, ofPred_and]
  exact (((convex_halfSpace_gt Complex.reLm.isLinear 0).inter
    (convex_halfSpace_lt Complex.reLm.isLinear h)).inter
    ((convex_halfSpace_gt Complex.imLm.isLinear (-d)).inter
      (convex_halfSpace_lt Complex.imLm.isLinear d))).isPreconnected

theorem edge_unique (hd : 0 < d) (hc : 0 < c) (hh : 2*c < h)
    {F G : ℂ → ℂ} (hf : DifferentiableOn ℂ F {z : ℂ | |z.im| < d})
    (hg : DifferentiableOn ℂ G (rectangle d h)) (hgc : ContinuousOn G (edge d h))
    (he : ∀ s : ℝ, c < s → s < h-c → F s = G s)
    (t : ℝ) (ht : |t| < d) : F (vertical t) = G (vertical t) := by
  have hch : c < h := by linarith
  have hp : 0 < h := hc.trans hch
  have hl : c < h-c := by linarith
  have hfr : DifferentiableOn ℂ F (rectangle d h) := hf.mono (fun _ hz => hz.2)
  have ha : EqOn F G (rectangle d h) := by
    apply (hfr.analyticOnNhd open_rectangle).eqOn_of_preconnected_of_mem_closure
      (hg.analyticOnNhd open_rectangle) connected_rectangle
      (show (c : ℂ) ∈ rectangle d h from ⟨⟨hc,hch⟩, by simpa using hd⟩)
    apply mem_closure_of_tendsto ((continuous_ofReal.tendsto c).mono_left
      (nhdsWithin_le_nhds (s := Ioi c)))
    filter_upwards [self_mem_nhdsWithin, eventually_lt_nhds hl |>.filter_mono
      (nhdsWithin_le_nhds (s := Ioi c))] with s (hs : c < s) hs'
    exact ⟨he s hs hs', fun e => hs.ne' (ofReal_injective e)⟩
  have hmem : vertical t ∈ edge d h := by simpa [edge, vertical, hp] using ht
  have hρ : Tendsto (fun s : ℝ => vertical t + s) (𝓝[>] 0) (𝓝 (vertical t)) := by
    have hc' : Continuous (fun s : ℝ => vertical t + s) := by fun_prop
    simpa using (hc'.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hr : ∀ᶠ s : ℝ in 𝓝[>] 0, vertical t + s ∈ rectangle d h := by
    filter_upwards [self_mem_nhdsWithin, hρ.eventually
      ((isOpen_lt continuous_re (continuous_const (y := h))).mem_nhds hmem.1.2)]
      with s (hs : 0 < s) hs'
    exact ⟨⟨by simpa [vertical] using hs, hs'⟩, by simpa using ht⟩
  have hs : Tendsto (fun s : ℝ => vertical t + s) (𝓝[>] 0)
      (𝓝[edge d h] (vertical t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ,hr.mono fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩⟩
  have hfc : ContinuousOn F (edge d h) := hf.continuousOn.mono (fun _ hz => hz.2)
  exact tendsto_nhds_unique_of_eventuallyEq ((hfc _ hmem).tendsto.comp hs)
    ((hgc _ hmem).tendsto.comp hs) (hr.mono fun _ h => ha h)

end UniqueCFT.GNS.Spectrum.Wick.TimeWindow
end
