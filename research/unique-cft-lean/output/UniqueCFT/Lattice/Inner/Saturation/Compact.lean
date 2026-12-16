module

public import UniqueCFT.Lattice.Inner.Saturation.Shift
public import UniqueCFT.Entropy.Inner.Saturation.Motion
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-! Uniformity in the relative lengths on compact subsets of the
positive half-line. The control is a secant at one fixed length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Real Selection
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {α a b g : ℝ} {q : ℝ → ℝ → ℝ} {t : ℕ → ℝ}

theorem fullContact_eq_unmasked (ν : CriticalState) (t : ℝ) :
    (fun a b => fullContact ν a b t) = maskedArms ν (fun _ => 1) t := by
  funext a b
  exact (weightedContact_one _ _ _ _).symm

theorem fullContact_law (ν : CriticalState) (t : ℝ) :
    ArmLaw (fun a b => fullContact ν a b t) (straightLog (planeEntropy ν) t) := by
  rw [fullContact_eq_unmasked]
  exact maskedArms_law ν unitMask t

theorem fullContact_limit (ν : CriticalState) (t : ℝ) (ha : 0 < a) :
    armLimit (fun a b => fullContact ν a b t) a = fullArm ν a t := by
  rw [fullContact_eq_unmasked]
  exact armLimit_one (planeStripEntropy ν) (exp_pos t) ha.le

/-- The full arm error in the probability on logarithmic shifts. -/
def armError (ν : CriticalState) (α : ℝ) (q : ℝ → ℝ → ℝ) (t a : ℝ) :=
  ∫ s, |fullArm ν a (t+s) - armLimit q a| ∂timeMeasure α

def contactError (ν : CriticalState) (α : ℝ) (q : ℝ → ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :=
  ∫ s, |fullContact ν p.1 p.2 (t+s) - q p.1 p.2| ∂timeMeasure α

theorem integrable_arm_error (ν : CriticalState) (hα : 0 < α) (q : ℝ → ℝ → ℝ) (t : ℝ)
    (ha : 0 < a) :
    Integrable (fun s => |fullArm ν a (t+s) - armLimit q a|) (timeMeasure α) := by
  let := timeMeasure.probability hα
  exact ((integrable_fullArm ν hα ha t).sub (integrable_const _)).abs

theorem armError_le (ν : CriticalState) (hα : 0 < α) (hq : ArmLaw q g)
    (t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    armError ν α q t b ≤ (1 + |b-a| / a) * armError ν α q t a +
      2 * (|b-a| / a) * armLimit q a := by
  let := timeMeasure.probability hα
  have h₁ := (integrable_arm_error ν hα q t ha).const_mul (1 + |b-a| / a)
  have h₂ := integrable_const (μ := timeMeasure α) (2 * (|b-a| / a) * armLimit q a)
  have h := integral_mono (integrable_arm_error ν hα q t hb) (h₁.add h₂)
    (fun s => by
      have he := (fullContact_law ν (t+s)).limit_error hq ha hb
      rw [fullContact_limit ν (t+s) hb,fullContact_limit ν (t+s) ha] at he
      exact he)
  simp only [Pi.add_apply,integral_add h₁ h₂,integral_const_mul,integral_const,probReal_univ,
    one_smul] at h
  exact h

theorem contactError_le (ν : CriticalState) (hα : 0 < α) (hq : ArmLaw q g)
    (t : ℝ) (ha : 0 < a) (hb : 0 < b) :
    contactError ν α q t (a,b) ≤ armError ν α q t a + armError ν α q t b +
      armError ν α q t (a+b) := by
  have h₁ := integrable_arm_error ν hα q t ha
  have h₂ := integrable_arm_error ν hα q t hb
  have h₃ := integrable_arm_error ν hα q t (add_pos ha hb)
  unfold contactError armError
  rw [← integral_add h₁ h₂]
  have hab : Integrable (fun s => |fullArm ν a (t+s) - armLimit q a| +
      |fullArm ν b (t+s) - armLimit q b|) (timeMeasure α) := h₁.add h₂
  rw [← integral_add hab h₃]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (hab.add h₃) ?_
  filter_upwards with s
  have he := (fullContact_law ν (t+s)).contact_error hq ha hb
  rw [fullContact_limit ν (t+s) ha,fullContact_limit ν (t+s) hb,
    fullContact_limit ν (t+s) (add_pos ha hb)] at he
  exact he

namespace Restored

variable (h : Restored ν α t q) (hα : 0 < α) (hq : ArmLaw q g)
include h hα hq

theorem moving_excess {ι : Type*} {l : Filter ι} {j : ι → ℕ} {v : ι → ℝ}
    (hj : Tendsto j l atTop) (hv : Tendsto v l (𝓝 a)) (ha : 0 < a) :
    Tendsto (fun x => armError ν α q (t (j x)) (v x)) l (𝓝 0) := by
  have he : Tendsto (fun x => |v x - a| / a) l (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_div] using ((hv.sub_const a).abs.div_const a)
  have hf : Tendsto (fun x => armError ν α q (t (j x)) a) l (𝓝 0) :=
    (h.excess a ha).comp hj
  have ht := ((he.const_add 1).mul hf).add ((he.const_mul 2).mul_const (armLimit q a))
  rw [mul_zero,mul_zero,zero_mul,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hv.eventually_const_lt ha] with x hx
  exact armError_le ν hα hq _ ha hx

theorem moving_contact {ι : Type*} {l : Filter ι} {j : ι → ℕ} {v w : ι → ℝ}
    (hj : Tendsto j l atTop) (hv : Tendsto v l (𝓝 a)) (hw : Tendsto w l (𝓝 b))
    (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun x => contactError ν α q (t (j x)) (v x,w x)) l (𝓝 0) := by
  have ht := ((h.moving_excess hα hq hj hv ha).add
    (h.moving_excess hα hq hj hw hb)).add
    (h.moving_excess hα hq hj (hv.add hw) (add_pos ha hb))
  rw [zero_add,zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ ht
  filter_upwards [hv.eventually_const_lt ha,hw.eventually_const_lt hb] with x hx hy
  exact contactError_le ν hα hq _ hx hy

theorem compact_excess {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0) :
    TendstoUniformlyOn (fun j => armError ν α q (t j)) (fun _ => 0) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hv : Tendsto (fun z : ℕ × ℝ => z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact (tendsto_const_nhds.prodMk_nhds
    (h.moving_excess hα hq tendsto_fst hv (hp hx))).mono_right (nhds_le_uniformity 0)

theorem compact_contact {K : Set (ℝ × ℝ)} (hk : IsCompact K) (hp : K ⊆ Ioi 0 ×ˢ Ioi 0) :
    TendstoUniformlyOn (fun j => contactError ν α q (t j)) (fun _ => 0) atTop K := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hk).mp
  apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
  intro x hx
  have hv : Tendsto (fun z : ℕ × (ℝ × ℝ) => z.2) (atTop ×ˢ 𝓝[K] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact (tendsto_const_nhds.prodMk_nhds
    (h.moving_contact hα hq tendsto_fst hv.fst_nhds hv.snd_nhds (hp hx).1 (hp hx).2)).mono_right
      (nhds_le_uniformity 0)

end Restored
end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
