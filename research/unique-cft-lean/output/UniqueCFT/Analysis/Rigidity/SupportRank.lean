module

public import UniqueCFT.Analysis.Rigidity.RegularChart
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! On the regular patch there is a sharp alternative. Either local
control holds at points of the given set or the first nonzero normal
form both vanishes and does not vanish on nonzero normal vectors.
The latter case requires at least two normal directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {p : AnalyticSupport A} {f : E → E} {P : E →L[ℝ] E}

def Mixed (p : AnalyticSupport A) (f : E → E) (P : E →L[ℝ] E) (n : ℕ) (x : E) : Prop :=
  (∃ u, P u = u ∧ diagonal (f ∘ p.lift) n (p.read x) u ≠ 0) ∧
  (∃ v, P v = v ∧ v ≠ 0 ∧ diagonal (f ∘ p.lift) n (p.read x) v = 0)

theorem Least.alternative (hp : p.Least) (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0)
    (hP : ∀ y, P (P y) = P y) (hV : ∀ y, y-P y ∈ p.plane) :
    (∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖)) ∨
    ∃ n > (0:ℕ), ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ p.Mixed f P n x := by
  have ha : AnalyticAt ℝ (f ∘ p.lift) 0 := hf.comp_of_eq p.analytic_lift p.lift_zero
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp ha.eventually_analyticAt
  have hq : AnalyticOnNhd ℝ (f ∘ p.lift) (ball (0:E) r) := hu
  have he : ∀ᶠ z in 𝓝 p.point, z ∈ A → (f ∘ p.lift) (p.read z) = 0 := by
    filter_upwards [hz,p.lift_read] with z hz' hr' h
    rw [Function.comp_apply,hr',hz' h]
  have ht : Tendsto p.read (𝓝 p.point) (𝓝 0) := by
    simpa only [p.zero] using p.analytic.continuousAt.tendsto
  rcases hp.normal_order hr hq he hP hV with h₀ | ⟨n,hn,hs,hj⟩
  · left
    have hm : ∀ᶠ z in 𝓝 p.point, f z = 0 := by
      filter_upwards [p.lift_read,ht.eventually h₀] with z h hz
      simpa only [Function.comp_apply,h] using hz
    have hv : Tendsto (fun z : E => p.point+z) (𝓝 0) (𝓝 p.point) := by
      have hc : Continuous (fun z : E => p.point+z) := continuous_const.add continuous_id
      simpa only [add_zero] using hc.tendsto 0
    exact frequently_nhds_iff.mpr fun _ hx _ =>
      ⟨p.point,hx,p.mem,localContraction_of_zero (hv.eventually hm)⟩
  by_cases h : ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖)
  · exact Or.inl h
  right
  refine ⟨n,hn,?_⟩
  unfold Seen at hs
  have hb : ∀ᶠ x in 𝓝 p.point, p.read x ∈ ball (0:E) r :=
    ht.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))
  apply (hs.and_eventually ((not_frequently.mp h).and
    (hb.and (p.contains.and p.straightens)))).mono
  rintro x ⟨⟨hx,hx'⟩,hh,hr',hv,hd⟩
  refine ⟨hx,hx',?_⟩
  by_contra! hfail
  exact hh ⟨hx,contraction_near hq hn hP hV hj hd (hv hx) hr' hfail⟩

theorem Mixed.rank {W : Submodule ℝ E} {x : E} {n : ℕ}
    (h : p.Mixed f P n x) (hm : ∀ y, P y ∈ W) : 1 < Module.finrank ℝ W := by
  obtain ⟨⟨u,hu,hn⟩,v,hv,hz,h₀⟩ := h
  by_contra! hle
  obtain ⟨w,hw⟩ := finrank_le_one_iff.mp hle
  obtain ⟨a,ha⟩ := hw ⟨u,hu ▸ hm u⟩
  obtain ⟨b,hb⟩ := hw ⟨v,hv ▸ hm v⟩
  have hau : a • (w:E) = u := congrArg Subtype.val ha
  have hbv : b • (w:E) = v := congrArg Subtype.val hb
  have hb' : b ≠ 0 := fun he => hz (by rw [← hbv,he,zero_smul])
  rw [← hbv,diagonal_scale] at h₀
  rw [← hau,diagonal_scale,smul_eq_zero_iff_right (pow_ne_zero n hb') |>.mp h₀,smul_zero] at hn
  exact hn rfl

theorem Least.low_codimension (hp : p.Least) (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0)
    (hd : Module.finrank ℝ E ≤ Module.finrank ℝ p.plane + 1) :
    ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖) := by
  obtain ⟨W,hw⟩ := Submodule.exists_isCompl p.plane
  let P := (W.projection p.plane hw.symm).toContinuousLinearMap
  have hm (y : E) : P y ∈ W := Submodule.projection_apply_mem hw.symm y
  have hP (y : E) : P (P y) = P y := Submodule.projection_apply_of_mem_left hw.symm (hm y)
  have hV (y : E) : y-P y ∈ p.plane := Submodule.sub_projection_mem hw.symm y
  refine (hp.alternative hf hz hP hV).resolve_right ?_
  rintro ⟨_,_,h⟩
  obtain ⟨_,_,hmix⟩ := h.exists
  have h₁ := hmix.rank hm
  have h₂ := Submodule.finrank_add_eq_of_isCompl hw
  omega

theorem rank_two (hA : A.Nonempty) (hf : ∀ x ∈ A, AnalyticAt ℝ f x)
    (hz : ∀ x ∈ A, f x = 0) (hd : Module.finrank ℝ E ≤ 2)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) := by
  obtain ⟨p,hp⟩ := exists_least hA
  have hr := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
    (p.no_isolation (hne p.point p.mem)))
  rw [finrank_bot] at hr
  exact (hp.low_codimension (hf _ p.mem) (.of_forall hz) (by omega)).exists

end UniqueCFT.Rigidity.AnalyticSupport
end
