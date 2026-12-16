module

public import UniqueCFT.Analysis.Rigidity.Chain.HilbertSpeed
public import UniqueCFT.Analysis.Rigidity.Chain.HilbertRelative
public import UniqueCFT.Analysis.Rigidity.NearCenter
import Mathlib.Tactic.Positivity

/-! The center estimates are uniform over nearby zeros admitting
Hilbert coordinates and short passages. The primitive itself and
the exponent of the passage may depend on the selected zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ}

theorem Relative.near_hilbert_centers [FiniteDimensional ℝ E] (h : Relative G f) :
    ∃ a > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ y in 𝓝 (0:E), f y = 0 →
      Chain.LocalHilbert (fun x => f (y+x)) →
      ∃ H : Center (fun x => f (y+x)), H.a = a ∧ H.b = 1 ∧ H.L = L := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.hilbert_ball
  obtain ⟨k,hk,hpos⟩ := h.positive
  let κ := k/2
  have hκ : 0 < κ := half_pos hk
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  have hm := smallPair_of_flat hf (paired_flat h.field hf h.vanishes)
    (show 0 < κ/24 by positivity)
  have hp := paired_pos h.field.continuousAt hk hpos
  refine ⟨κ/2,by positivity,κ/4+K^2/κ,by positivity,?_⟩
  filter_upwards [hm.translate,h.regular.eventually (by simp),
    eventually_eventually_nhds.mpr hp,closedBall_mem_nhds (0:E) (half_pos hr)]
    with y hy hf' hp' hY
  intro hz hgeom
  let f' := fun x => f (y+x)
  let ω' : Form E := fun x => paired G f (y+x)
  obtain ⟨S,hn,hsub,hcomp,hfill,D,hD,α,hα,hpass⟩ := hgeom (r/2) (half_pos hr)
  obtain ⟨hb,H,C,hH⟩ := hs y hY S hn hcomp hsub hz hfill
  have hC := hH.nonneg
  have hl : Tendsto (fun x : E => y+x) (𝓝 0) (𝓝 y) := by
    have hu : Continuous (fun x : E => y+x) := continuous_const.add continuous_id
    simpa only [add_zero] using hu.tendsto 0
  have hu : Tendsto f' (𝓝 (0:E)) (𝓝 0) := by
    simpa only [f',hz,Function.comp_def] using hf'.continuousAt.tendsto.comp hl
  have ha : ∀ᶠ x in 𝓝 (0:E), κ*‖f' x‖^2 ≤ ω' x (f' x) :=
    (hl.eventually hp').mono fun x hx => hx (f' x)
  refine hH.center_one hn hy hκ (Eventually.mono hn hb) ha hu hα
    (D := (K*D+C*(2*(r/2))*(2*D+1))*D+1) ?_
  filter_upwards [hpass,hn] with x hx hs'
  obtain ⟨p,h₀,h₁,hm',hv⟩ := hx
  rcases (norm_nonneg (f (y+x))).eq_or_lt with hx|hx
  · rw [hH.vanishes x hs' hx.symm,abs_zero]
    positivity
  exact (hH.along (half_pos hr) hsub hK hb hD hx h₀ h₁ hm' hv).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

end UniqueCFT.Rigidity
end

