module

public import UniqueCFT.Analysis.Rigidity.Chord
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A flat residual and a flat one-form make the chord error arbitrarily
small relative to the sum of the first-order residual cost and the
quadratic displacement cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {H : E → ℝ} {f : E → E} {ω : Form E} {C : ℝ}

def SmallPair (f : E → E) (ω : Form E) (η : ℝ) : Prop :=
  ∀ᶠ z : E × E in 𝓝 (0,0), ‖f z.1-f z.2‖ ≤ ‖z.1-z.2‖ ∧
    ‖ω z.1-ω z.2‖ ≤ η*‖z.1-z.2‖

theorem smallPair_of_flat (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0)
    (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    {η : ℝ} (hη : 0 < η) : SmallPair f ω η := by
  unfold SmallPair
  simpa only [zero_apply,sub_zero,one_mul] using
    (hf.isLittleO.bound one_pos).and (hw.isLittleO.bound hη)

theorem Primitive.near_of_small (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) {η : ℝ} (hη : 0 < η) (hsmall : SmallPair f ω η) :
    ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
      |H y-H x-ω x (y-x)| ≤ η*(‖f x‖+2*‖y-x‖)*‖y-x‖ := by
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  rw [← ball_prod_same] at hb
  obtain ⟨R',hR',hs'⟩ := Metric.mem_nhds_iff.mp hs
  have hc := h.nonneg
  let r := min (min R R') (η/(4*(C+1)))
  have hr : 0 < r := by unfold r; positivity
  have hrR : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hrR' : r ≤ R' := (min_le_left _ _).trans (min_le_right _ _)
  have hc' : 4*C*r ≤ η := by
    have hle : r ≤ η/(4*(C+1)) := min_le_right _ _
    linarith only [hr,(le_div_iff₀ (by positivity)).mp hle]
  refine ⟨r,hr,fun x hx y hy => ?_⟩
  refine (h.chord (R := r) (V := ‖f x‖+‖y-x‖) (M := η*‖y-x‖) (by positivity)
    ?_).trans ?_
  · intro t ht
    let z := x+t • (y-x)
    have hz : z ∈ ball (0:E) r := (convex_ball _ _).add_smul_sub_mem hx hy ht
    have hd : ‖z-x‖ ≤ ‖y-x‖ := by
      rw [show z-x = t • (y-x) from add_sub_cancel_left x _,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have hp := hb (z,x) ⟨ball_subset_ball hrR hz,ball_subset_ball hrR hx⟩
    refine ⟨hs' (ball_subset_ball hrR' hz),?_,?_,hp.2.trans (mul_le_mul_of_nonneg_left hd hη.le)⟩
    · simpa only [dist_zero_right] using (mem_ball.mp hz).le
    · exact sub_le_iff_le_add'.mp ((norm_sub_norm_le (f z) (f x)).trans (hp.1.trans hd))
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right hc' (add_nonneg (norm_nonneg (f x)) (norm_nonneg (y-x)))]

theorem Primitive.near (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∀ y ∈ ball (0:E) r,
      |H y-H x-ω x (y-x)| ≤ η*(‖f x‖+2*‖y-x‖)*‖y-x‖ := by
  exact h.near_of_small hs hη (smallPair_of_flat hf hw hη)

theorem Primitive.regular (h : Primitive S (fun x => ‖f x‖) ω H C)
    (hs : S ∈ 𝓝 (0:E)) (hf : HasStrictFDerivAt f (0 : E →L[ℝ] E) 0) (hw : HasStrictFDerivAt ω (0 : E →L[ℝ] E →L[ℝ] ℝ) 0)
    {K : ℝ} (hb : ∀ᶠ x in 𝓝 (0:E), ‖ω x‖ ≤ K*‖f x‖) :
    ∀ᶠ x in 𝓝 (0:E), ContinuousAt H x ∧
      ∀ᶠ y in 𝓝 x, |H y-H x| ≤ ((K+1)*‖f x‖+2*‖y-x‖)*‖y-x‖ := by
  obtain ⟨r,hr,hq⟩ := h.near hs hf hw one_pos
  filter_upwards [ball_mem_nhds (0:E) hr, hb] with x hx hb'
  let g (y : E) := ((K+1)*‖f x‖+2*‖y-x‖)*‖y-x‖
  have hu : ∀ᶠ y in 𝓝 x, |H y-H x| ≤ g y := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have ht : |ω x (y-x)| ≤ K*‖f x‖*‖y-x‖ := by
      rw [← Real.norm_eq_abs]
      exact ((ω x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
    have he := hq x hx y hy
    unfold g
    linarith only [he,ht,abs_sub_abs_le_abs_sub (H y-H x) (ω x (y-x))]
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr ?_,hu⟩
  have hg : Tendsto g (𝓝 x) (𝓝 0) := by
    have hg : Continuous g := by unfold g; fun_prop
    simpa only [g,sub_self,norm_zero,mul_zero] using hg.tendsto x
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hu) hg

end UniqueCFT.Rigidity
end
