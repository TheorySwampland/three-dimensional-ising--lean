module

public import UniqueCFT.Analysis.Rigidity.Assemble
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduction of the skew derivative of the residual in a varying
pairing to circulation of a single one-form. The pairing need not
be symmetric away from the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {G : E → E →L[ℝ] E →L[ℝ] ℝ} {κ A : ℝ}

def paired (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E) : Form E := fun x => G x (f x)

theorem paired_flat (hg : ContDiffAt ℝ 1 G 0)
    (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) (hz : f 0 = 0) :
    HasStrictFDerivAt (paired G f) (0 : E →L[ℝ] E →L[ℝ] ℝ) 0 := by
  unfold paired
  simpa only [hz,map_zero,ContinuousLinearMap.comp_zero,add_zero] using!
    (hg.hasStrictFDerivAt_fderiv one_ne_zero).clm_apply hf

omit [NormedSpace ℝ E] in
private theorem small_change {F : Type*} [NormedAddCommGroup F] {g : E → F}
    (hg : ContinuousAt g 0) (hκ : 0 < κ) : ∀ᶠ x in 𝓝 (0:E), ‖g x-g 0‖ < κ/2 := by
  have h : ContinuousAt (fun x => ‖g x-g 0‖) 0 := (hg.sub continuousAt_const).norm
  exact h.eventually (eventually_lt_nhds (by simpa only [sub_self,norm_zero] using half_pos hκ))

theorem paired_pos (hg : ContinuousAt G 0) (hκ : 0 < κ)
    (hp : ∀ u, κ*‖u‖^2 ≤ G 0 u u) :
    ∀ᶠ x in 𝓝 (0:E), ∀ u, κ/2*‖u‖^2 ≤ G x u u := by
  filter_upwards [small_change (g := G) hg hκ] with x hx
  intro u
  have hl := hx.le
  have h := (G x-G 0).le_of_opNorm₂_le_of_le hl (le_refl ‖u‖) (le_refl ‖u‖)
  rw [Real.norm_eq_abs,sub_apply,sub_apply] at h
  linarith only [(abs_le.mp h).1,hp u]

theorem paired_skew {x : E} {B K : ℝ} (hg : DifferentiableAt ℝ G x)
    (hf : DifferentiableAt ℝ f x) (hb : ∀ u, ‖fderiv ℝ G x u‖ ≤ B*‖u‖) (hk : A+2*B ≤ 2*K)
    (hs : ∀ a b, |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤
      A*‖f x‖*‖a‖*‖b‖) (a b : E) :
    |fderiv ℝ (paired G f) x a b - fderiv ℝ (paired G f) x b a| ≤
      2*(K*‖f x‖)*‖a‖*‖b‖ := by
  have he (u v : E) : |fderiv ℝ G x u (f x) v| ≤ B*‖u‖*‖f x‖*‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ G x) u (f x)).le_of_opNorm_le
      ((fderiv ℝ G x u).le_of_opNorm_le (hb u) _) _
  unfold paired
  rw [fderiv_clm_apply hg hf]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (he a b)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (he b a)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (hs a b)
  have ht := mul_le_mul_of_nonneg_right hk
    (show 0 ≤ ‖f x‖*‖a‖*‖b‖ by positivity)
  rw [abs_le]
  constructor <;> linarith only [ht,h₁,h₂,h₃,h₄,h₅,h₆]

/-- Local input from a positive pairing with skew error of the order
of the residual. -/
structure Relative (G : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → E) : Prop where
  field : ContDiffAt ℝ 1 G 0
  regular : ContDiffAt ℝ 1 f 0
  vanishes : f 0 = 0
  flat : HasFDerivAt f (0 : E →L[ℝ] E) 0
  positive : ∃ κ > (0:ℝ), ∀ u, κ*‖u‖^2 ≤ G 0 u u
  skew : ∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a b,
    |G x (fderiv ℝ f x a) b-G x (fderiv ℝ f x b) a| ≤ A*‖f x‖*‖a‖*‖b‖

private theorem field_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : E → F} (hg : ContDiffAt ℝ 1 g 0) :
    ∃ B > (0:ℝ), ∀ᶠ x in 𝓝 (0:E), ‖g x‖ ≤ B ∧ ∀ u, ‖fderiv ℝ g x u‖ ≤ B*‖u‖ := by
  let B := ‖g 0‖ + ‖fderiv ℝ g 0‖ + 1
  have h₁ : ‖g 0‖ < B := by unfold B; linarith only [norm_nonneg (fderiv ℝ g 0)]
  have h₂ : ‖fderiv ℝ g 0‖ < B := by unfold B; linarith only [norm_nonneg (g 0)]
  refine ⟨B,(norm_nonneg _).trans_lt h₁,?_⟩
  filter_upwards [hg.continuousAt.norm.eventually (eventually_lt_nhds h₁),
    (hg.continuousAt_fderiv one_ne_zero).norm.eventually (eventually_lt_nhds h₂)] with x hx hy
  exact ⟨hx.le,(fderiv ℝ g x).le_of_opNorm_le hy.le⟩

variable [ProperSpace E]

theorem Relative.ball (h : Relative G f) :
    ∃ K ≥ (0:ℝ), ∃ r > (0:ℝ), ∀ s : ℝ, s ≤ r →
      (∀ x ∈ closedBall (0:E) s, ‖paired G f x‖ ≤ K*‖f x‖) ∧
      Circulation (closedBall (0:E) s) (fun x => ‖f x‖) (paired G f) K := by
  obtain ⟨A,hA⟩ := h.skew
  obtain ⟨B,hB,hb⟩ := field_bound h.field
  let K := max B (A+2*B)
  have hk : 0 ≤ K := hB.le.trans (le_max_left _ _)
  have hk' : A+2*B ≤ 2*K := by linarith only [hk,show A+2*B ≤ K from le_max_right _ _]
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (hb.and (hA.and ((h.field.eventually (by simp)).and
      (h.regular.eventually (by simp)))))
  refine ⟨K,hk,r,hr,?_⟩
  intro s hs
  have hn := closedBall_subset_closedBall (x := (0:E)) hs
  have hw (x : E) (hx : x ∈ closedBall (0:E) s) : ContDiffAt ℝ 1 (paired G f) x := by
    obtain ⟨hg,hf⟩ := (hu (hn hx)).2.2
    exact hg.clm_apply hf
  refine ⟨fun x hx => (G x).le_of_opNorm_le
    ((hu (hn hx)).1.1.trans (le_max_left _ _)) _,?_⟩
  refine circulation_of_derivative (A := fderiv ℝ (paired G f))
    (convex_closedBall _ _) (isCompact_closedBall _ _)
    (fun x hx => ((hw x hx).differentiableAt one_ne_zero).hasFDerivAt)
    (fun x hx => ((hw x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt) ?_
  intro x hx
  obtain ⟨⟨_,hb⟩,hs,hg,hf⟩ := hu (hn hx)
  exact paired_skew (hg.differentiableAt one_ne_zero) (hf.differentiableAt one_ne_zero)
    hb hk' hs

theorem Relative.hasCenter (h : Relative G f)
    (q : ∀ r > (0:ℝ), ∃ s ∈ Ioc (0:ℝ) r,
      Nonempty (ControlledCone (closedBall (0:E) s) (fun x => ‖f x‖)))
    (d : Descent (fun x => ‖f x‖)) : Nonempty (Center f) := by
  obtain ⟨K,hK,r,hr,hs⟩ := h.ball
  obtain ⟨s,hs',⟨c⟩⟩ := q r hr
  obtain ⟨κ,hκ,hp⟩ := h.positive
  obtain ⟨hb,ht⟩ := hs s hs'.2
  have hf := h.regular.hasStrictFDerivAt h.flat one_ne_zero
  exact c.hasCenter d (closedBall_mem_nhds _ hs'.1) h.vanishes
    ((h.regular.eventually (by simp)).mono fun _ hu => hu.continuousAt)
    hf (paired_flat h.field hf h.vanishes) (half_pos hκ) hK hb
    ((paired_pos h.field.continuousAt hκ hp).mono fun x hu => hu (f x)) ht

end UniqueCFT.Rigidity
end
