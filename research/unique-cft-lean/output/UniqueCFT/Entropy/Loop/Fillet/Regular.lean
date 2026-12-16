module

public import UniqueCFT.Entropy.Loop.Fillet.Derivative
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp

/-! The vertical sweeps are continuously differentiable and monotone.
The angular sweep begins at zero, where the depth itself has zero
first derivative and traps the height between two tangent functions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real Filter
open scoped Topology

variable {s u β : ℝ}

theorem height_deriv_s_closed (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2)) (x : ℝ) :
    HasDerivAt (fun a => height a u β x) (velS s u β x) s := by
  rcases hb.1.eq_or_lt with he|he
  · subst β
    have hz := (phase_mem hb s u x)
    simp only [height_zero,velS,le_antisymm hz.2 hz.1,cos_zero,sub_self,zero_div]
    exact hasDerivAt_const _ _
  exact height_deriv_s hs hu ⟨he,hb.2⟩ x

theorem height_deriv_b_closed (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Icc 0 (1/2)) (x : ℝ) :
    HasDerivAt (fun a => height s u a x) (velB s u β x) β := by
  rcases hb.1.eq_or_lt with he|he
  · subst β
    have hz := phase_mem hb s u x
    rw [velB,le_antisymm hz.2 hz.1,sub_zero,sin_zero,mul_zero,zero_div,
      hasDerivAt_iff_tendsto_slope]
    have hd : HasDerivAt (fun a => depth s u a) 0 0 := by
      simpa only [id_eq,zero_mul,one_mul,zero_add,sin_zero,mul_zero] using
        depth_deriv (hasDerivAt_const (0:ℝ) s) (hasDerivAt_id (0:ℝ)) u
    refine squeeze_zero_norm ?_ (tendsto_zero_iff_norm_tendsto_zero.mp hd.tendsto_slope)
    intro a
    have he : depth s u 0 = 0 := by simp [depth]
    have hr := height_range hs hu a x
    simp only [slope_def_field,height_zero,he,sub_zero,norm_div,Real.norm_eq_abs,
      abs_of_nonneg hr.1,abs_of_nonneg (hr.1.trans hr.2)]
    exact div_le_div_of_nonneg_right hr.2 (abs_nonneg _)
  exact height_deriv_b hs hu ⟨he,hb.2⟩ x

private theorem c1_mono {f v : ℝ → ℝ} {D : Set ℝ} (hc : Convex ℝ D)
    (hu : UniqueDiffOn ℝ D) (hd : ∀ x ∈ D, HasDerivAt f (v x) x)
    (hn : ∀ x ∈ D, 0 ≤ v x) (hv : ContinuousOn v D) :
    ContDiffOn ℝ 1 f D ∧ MonotoneOn f D := by
  have hf : DifferentiableOn ℝ f D :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  refine ⟨(contDiffOn_one_iff_derivWithin hu).mpr ⟨hf,hv.congr ?_⟩,
    monotoneOn_of_deriv_nonneg hc hf.continuousOn (hf.mono interior_subset) ?_⟩
  · exact fun x hx => (hd x hx).hasDerivWithinAt.derivWithin (hu x hx)
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn _ (interior_subset hx)

theorem height_regular_s (hu : 0 < u) (hb : β ∈ Icc 0 (1/2)) (x : ℝ) :
    ContDiffOn ℝ 1 (fun a => height a u β x) (Ioi 0) ∧
      MonotoneOn (fun a => height a u β x) (Ioi 0) := by
  apply c1_mono (v := fun a => velS a u β x) (convex_Ioi _) (uniqueDiffOn_Ioi _)
    (fun _ hs => height_deriv_s_closed hs hu hb x) (fun a _ => (velS_bounds hb a u x).1)
  intro a ha
  have hp : 0 < a := ha
  have hc : ContinuousAt (fun a => phase a u β x) a := by
    unfold phase coord
    apply continuous_arcsin.continuousAt.comp
    fun_prop (disch := positivity)
  have ht := phase_mem hb a u x
  have hn := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans hb.2⟩)
  exact ((continuousAt_const.sub (continuous_cos.continuousAt.comp
    (continuousAt_const.sub hc))).div (continuous_cos.continuousAt.comp hc) hn.ne').continuousWithinAt

theorem height_regular_b (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    ContDiffOn ℝ 1 (fun a => height s u a x) (Icc 0 (1/2)) ∧
      MonotoneOn (fun a => height s u a x) (Icc 0 (1/2)) := by
  apply c1_mono (v := fun a => velB s u a x) (convex_Icc (0:ℝ) (1/2)) (uniqueDiffOn_Icc (by norm_num))
    (fun _ hb => height_deriv_b_closed hs hu hb x) (fun _ hb => (velB_bounds hs hu hb x).1)
  intro a ha
  have hc : ContinuousAt (fun a => phase s u a x) a := by
    unfold phase coord
    apply continuous_arcsin.continuousAt.comp
    fun_prop
  have ht := phase_mem ha s u x
  have hn := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower ⟨ht.1,ht.2.trans ha.2⟩)
  exact ((continuousAt_const.mul (continuous_sin.continuousAt.comp
    (continuousAt_id.sub hc))).div (continuous_cos.continuousAt.comp hc) hn.ne').continuousWithinAt

theorem height_monotone_s (hu : 0 < u) (hb : β ∈ Icc 0 (1/2)) (x : ℝ) :
    MonotoneOn (fun a => height a u β x) (Ioi 0) :=
  (height_regular_s hu hb x).2

theorem height_monotone_b (hs : 0 < s) (hu : 0 < u) (x : ℝ) :
    MonotoneOn (fun a => height s u a x) (Icc 0 (1/2)) :=
  (height_regular_b hs hu x).2

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
