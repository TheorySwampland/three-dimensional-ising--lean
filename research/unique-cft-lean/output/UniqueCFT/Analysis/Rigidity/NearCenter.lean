module

public import UniqueCFT.Analysis.Rigidity.Straighten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform gain and error constants at a variable nearby fixed point.
The slope coefficient becomes one by a small increase of the exponent
and a further restriction of the neighborhood. The latter restriction,
and the exponent itself, may depend on the chosen point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {v H : E → ℝ} {ω : Form E} {f : E → E}
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {κ K C D α : ℝ}

theorem SmallPair.translate (h : SmallPair f ω α) :
    ∀ᶠ a in 𝓝 (0:E), SmallPair (fun x => f (a+x)) (fun x => ω (a+x)) α := by
  have ht : Tendsto (fun a : E => (a,a)) (𝓝 0) (𝓝 (0,0)) :=
    tendsto_id.prodMk_nhds tendsto_id
  unfold SmallPair at h ⊢
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr h)] with a ha
  have hu : Tendsto (fun z : E × E => (a+z.1,a+z.2)) (𝓝 (0,0)) (𝓝 (a,a)) := by
    have hc : Continuous (fun z : E × E => (a+z.1,a+z.2)) :=
      (continuous_const.add continuous_fst).prodMk (continuous_const.add continuous_snd)
    simpa only [add_zero] using hc.tendsto (0,0)
  filter_upwards [hu.eventually ha] with z hz
  simpa only [add_sub_add_left_eq_sub] using hz

theorem Circulation.translate {T : Set E} (h : Circulation T v ω K)
    {a : E} (hs : ∀ x ∈ S, a+x ∈ T) :
    Circulation S (fun x => v (a+x)) (fun x => ω (a+x)) K := by
  intro ε hε
  obtain ⟨δ,hδ,ht⟩ := h ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy z hz hxy hxz
  simpa only [edge,add_sub_add_left_eq_sub] using ht _ (hs x hx) _ (hs y hy) _ (hs z hz)
    (by rwa [add_sub_add_left_eq_sub]) (by rwa [add_sub_add_left_eq_sub])

omit [NormedSpace ℝ E] in
private theorem slope_one (ha : 0 < α) (hv : ∀ x, 0 ≤ v x)
    (ht : Tendsto v (𝓝 (0:E)) (𝓝 0)) (hh : ∀ᶠ x in 𝓝 (0:E), |H x| ≤ D*(v x)^(1+α)) :
    ∀ᶠ x in 𝓝 (0:E), |H x|^((1+α/2)⁻¹) ≤ v x := by
  have hu : Tendsto (fun x => D*(v x)^(α/2)) (𝓝 (0:E)) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => D*t^(α/2)) 0 :=
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (half_pos ha).le))
    simpa only [Function.comp_def,Real.zero_rpow (half_pos ha).ne',mul_zero] using h.tendsto.comp ht
  filter_upwards [hh,hu.eventually_le_const zero_lt_one] with x hx he
  have hl : |H x| ≤ (v x)^(1+α/2) := by
    apply hx.trans
    rw [show 1+α = α/2+(1+α/2) by ring,
      Real.rpow_add_of_nonneg (hv x) (by positivity) (by positivity),← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (hv x) _) he
  exact (Real.rpow_le_rpow (abs_nonneg _) hl (by positivity)).trans_eq
    (Real.rpow_rpow_inv (hv x) (by positivity))

theorem Primitive.center_one (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hsmall : SmallPair f ω (κ/24))
    (hκ : 0 < κ) (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖)
    (hp : ∀ᶠ x in 𝓝 (0:E), κ*‖f x‖^2 ≤ ω x (f x))
    (hf : Tendsto f (𝓝 (0:E)) (𝓝 0)) (hα : α ∈ Ioc (0:ℝ) 1)
    (hh : ∀ᶠ x in 𝓝 (0:E), |H x| ≤ D*‖f x‖^(1+α)) :
    ∃ R : Center f, R.a = κ/2 ∧ R.b = 1 ∧ R.L = κ/4+K^2/κ := by
  have ha := hα.1
  have ht : Tendsto (fun x => ‖f x‖) (𝓝 (0:E)) (𝓝 0) := by
    simpa only [norm_zero] using hf.norm
  have hu := slope_one ha (fun _ => norm_nonneg _) ht hh
  refine ⟨⟨H,(1+α/2)⁻¹,κ/2,1,κ/4+K^2/κ,?_,?_,by positivity,one_pos,by positivity,
    ?_,h.gain_of_small hs hsmall hκ hb hp⟩,rfl,rfl,rfl⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith only [hα.2])
  · rw [inv_lt_one₀ (by positivity)]
    linarith only [ha]
  · simpa only [one_mul] using hu

theorem Relative.near_centers [ProperSpace E] (h : Relative G f) :
    ∃ a > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ y in 𝓝 (0:E), f y = 0 →
      LocalContraction (fun x => ‖f (y+x)‖) →
      ∃ H : Center (fun x => f (y+x)), H.a = a ∧ H.b = 1 ∧ H.L = L := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨hw,ht⟩ := hs r le_rfl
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
  obtain ⟨S,hn,hsub,⟨q⟩,D,hD,α,hα,hp⟩ := hgeom (r/2) (half_pos hr)
  have hi : ∀ x ∈ S, y+x ∈ closedBall (0:E) r := by
    intro x hx
    have hx' := hsub hx
    rw [mem_closedBall,dist_zero_right] at hx' hY ⊢
    exact (norm_add_le _ _).trans (by linarith only [hx',hY])
  have hb : ∀ x ∈ S, ‖ω' x‖ ≤ K*‖f' x‖ := fun x hx => hw _ (hi x hx)
  obtain ⟨H,C,hH⟩ := q.primitive hK (fun _ _ => norm_nonneg _) hb (ht.translate hi)
  have hC := hH.nonneg
  have hl : Tendsto (fun x : E => y+x) (𝓝 0) (𝓝 y) := by
    have hc : Continuous (fun x : E => y+x) := continuous_const.add continuous_id
    simpa only [add_zero] using hc.tendsto 0
  have hu : Tendsto f' (𝓝 (0:E)) (𝓝 0) := by
    simpa only [f',hz,Function.comp_def] using hf'.continuousAt.tendsto.comp hl
  have ha : ∀ᶠ x in 𝓝 (0:E), κ*‖f' x‖^2 ≤ ω' x (f' x) :=
    (hl.eventually hp').mono fun x hx => hx (f' x)
  refine hH.center_one hn hy hκ (Eventually.mono hn hb) ha hu hα
    (D := (K*D+C*(2*(r/2))*(2*D+1))*D+1) ?_
  filter_upwards [hp,hn] with x hx hs'
  obtain ⟨p,h₀,h₁,hm,hv⟩ := hx
  rcases (norm_nonneg (f (y+x))).eq_or_lt with hx | hx
  · rw [hH.vanishes x hs' hx.symm,abs_zero]
    positivity
  exact (hH.along (half_pos hr) hsub hK hb hD hx h₀ h₁ hm hv).trans
    (mul_le_mul_of_nonneg_right (lt_add_one _).le (by positivity))

end UniqueCFT.Rigidity
end
