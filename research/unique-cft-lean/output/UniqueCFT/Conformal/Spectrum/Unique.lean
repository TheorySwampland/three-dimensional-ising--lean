module

public import UniqueCFT.Conformal.Domain.Tube

/-! Boundary uniqueness and composition of bounded strongly holomorphic
translation axes. No operator norm continuity at the real edge is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set Complex
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : ℂ → E} {A B : ℝ}

namespace UpperBound

theorem unique (hF : UpperBound F A) (hG : UpperBound G B)
    (h : ∀ t : ℝ, F t = G t) {z : ℂ} (hz : 0 ≤ z.im) :
    F z = G z := by
  rcases hz.eq_or_lt with he | he
  · have hz' : (z.re : ℂ) = z := Complex.ext rfl (by simp [← he])
    exact hz' ▸ h z.re
  let R := ‖z‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hd : 0 < intervalRate 1 R * z.im :=
    mul_pos (intervalRate_pos one_pos hR) he
  have hu : 0 ≤ A+B := add_nonneg
    ((norm_nonneg _).trans (hF.bound z he.le)) ((norm_nonneg _).trans (hG.bound z he.le))
  have hi (L : ℝ) (hL : 0 ≤ L) :
      ‖F z - G z‖ ≤ (A+B) * Real.exp (-(L * (intervalRate 1 R * z.im))) := by
    refine halfPlane_decay (F := fun z => F z - G z) (a := 0) (b := 1)
      (hF.hol.sub hG.hol) (hF.cont.sub hG.cont)
      (fun w hw => (norm_sub_le _ _).trans (add_le_add (hF.bound w hw) (hG.bound w hw)))
      (fun t _ => ?_) hL (by norm_num) one_pos he ?_ ?_
    · rw [h, sub_self, norm_zero]
      exact mul_nonneg hu (Real.exp_pos _).le
    · simp [R]
    · rw [norm_sub_rev, ofReal_one]
      simpa [R] using norm_sub_le z (1 : ℂ)
  have hv : Tendsto (fun L : ℝ => -(L * (intervalRate 1 R * z.im))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hd)
  have hv' := (Real.tendsto_exp_atBot.comp hv).const_mul (A+B)
  rw [mul_zero] at hv'
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hv' ((eventually_ge_atTop 0).mono fun L hL => hi L hL)))

theorem shift (h : UpperBound F A) {w : ℂ} (hw : 0 ≤ w.im) :
    UpperBound (fun z => F (z+w)) A where
  hol := h.hol.comp (differentiable_id.add_const w).differentiableOn
    (fun z hz => show 0 < (z+w).im by rw [add_im]; exact add_pos_of_pos_of_nonneg hz hw)
  cont := h.cont.comp (continuous_id.add continuous_const).continuousOn
    (fun z hz => show 0 ≤ (z+w).im by rw [add_im]; exact add_nonneg hz hw)
  bound z hz := h.bound _ (by rw [add_im]; exact add_nonneg hz hw)

theorem scale (h : UpperBound F A) {t : ℝ} (ht : 0 < t) :
    UpperBound (fun z => F (t * z)) A where
  hol := h.hol.comp (differentiable_const (t : ℂ) |>.mul differentiable_id).differentiableOn
    (fun z hz => show 0 < ((t : ℂ) * z).im by simpa using mul_pos ht (show 0 < z.im from hz))
  cont := h.cont.comp (continuous_const.mul continuous_id).continuousOn
    (fun z hz => show 0 ≤ ((t : ℂ)*z).im by simpa using mul_nonneg ht.le (show 0 ≤ z.im from hz))
  bound z hz := h.bound _ (by simpa using mul_nonneg ht.le hz)

end UpperBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace TubeAxis

theorem tendsto_apply (T : TubeAxis H) {ι : Type*} {l : Filter ι} {g : ι → ℂ} {z : ℂ}
    {f : ι → H} {x : H} (hz : 0 ≤ z.im)
    (hg : Tendsto g l (𝓝[{w : ℂ | 0 ≤ w.im}] z)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => T.act (g i) (f i)) l (𝓝 (T.act z x)) := by
  have he : Tendsto (fun i => T.act (g i) (f i - x)) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((tendsto_nhdsWithin_iff.mp hg).2.mono fun i hi => T.contract hi (f i - x)) ?_
    exact tendsto_iff_norm_sub_tendsto_zero.mp hf
  have ha := he.add (((T.upper x).cont z hz).tendsto.comp hg)
  simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using ha

theorem product (T : TubeAxis H) {F : ℂ → H} (hF : UpperBound F A) :
    UpperBound (fun z => T.act z (F z)) A := by
  constructor
  · intro z hz
    have hop : {w : ℂ | 0 < w.im} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_im).mem_nhds hz
    let v := deriv (fun w => T.act w (F z)) z
    let u := deriv F z
    have hv : HasDerivAt (fun w => T.act w (F z)) v z :=
      ((T.upper (F z)).hol.differentiableAt hop).hasDerivAt
    have hu : HasDerivAt F u z := (hF.hol.differentiableAt hop).hasDerivAt
    suffices HasDerivAt (fun w => T.act w (F w)) (T.act z u + v) z from
      this.differentiableAt.differentiableWithinAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hv hu ⊢
    have hg : Tendsto (fun h : ℂ => z + h) (𝓝[≠] 0) (𝓝[{w : ℂ | 0 ≤ w.im}] z) := by
      have ha : Tendsto (fun h : ℂ => z + h) (𝓝[≠] 0) (𝓝 z) := by
        simpa using (tendsto_const_nhds (x := z)).add
          (tendsto_nhdsWithin_of_tendsto_nhds (a := (0 : ℂ)) (s := {0}ᶜ) tendsto_id)
      exact tendsto_nhdsWithin_iff.mpr ⟨ha, (ha.eventually hop).mono
        fun h hh => (show 0 < (z+h).im from hh).le⟩
    refine ((T.tendsto_apply (show 0 < z.im from hz).le hg hu).add hv).congr
      (fun h => ?_)
    simp only [map_smul, map_sub, ← smul_add, sub_add_sub_cancel]
  · exact fun z hz => T.tendsto_apply hz (tendsto_id) (hF.cont z hz)
  · exact fun z hz => (T.contract hz _).trans (hF.bound z hz)

end TubeAxis
end UniqueCFT.Diamond.Domain
end
