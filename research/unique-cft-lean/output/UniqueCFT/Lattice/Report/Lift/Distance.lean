module

public import UniqueCFT.Lattice.Report.Lift.Overlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same quadratic discrepancy on kernels and microscopic
reports. A shared physical realization transfers both directions
of the estimate, including vanishing input discrepancies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Restart
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t : ℕ → ℕ} {μ : FieldLaw} {K H U T : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)} {Y Z : ∀ j, Allowed P (t j)} {D E : ℝ}

structure Joint (s : ℕ → ℕ) (W V : ∀ j, Allowed P (s j)) (μ : FieldLaw)
    (K H : Kernel P.menu.A) : Prop where
  left : Paired s W W μ K K
  right : Paired s V V μ H H
  both : Paired s W V μ K H

structure Within (P : Protocol ν p) (μ : FieldLaw) (K H : Kernel P.menu.A) (D : ℝ) : Prop where
  mark : (∫ X, ((K X).mean P.menu.mark - (H X).mean P.menu.mark)^2 ∂μ.toMeasure) ≤ D^2
  mass : ∀ b, (∫ X, ((K X).mass b - (H X).mass b)^2 ∂μ.toMeasure) ≤ D^2

theorem Within.two (P : Protocol ν p) (μ : FieldLaw) (K H : Kernel P.menu.A) : Within P μ K H 2 := by
  have aux (f g : TemperedField → ℝ) (hf : ∀ X, |f X| ≤ 1) (hg : ∀ X, |g X| ≤ 1) :
      (∫ X, (f X-g X)^2 ∂μ.toMeasure) ≤ 2^2 := by
    apply le_trans _ (show (∫ _ : TemperedField, (2:ℝ)^2 ∂μ.toMeasure) ≤ 2^2 by simp)
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable_const _)
    apply Eventually.of_forall
    intro X
    change (f X-g X)^2 ≤ (2:ℝ)^2
    rw [← sq_abs (f X-g X)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      ((add_le_add (hf X) (hg X)).trans_eq (by norm_num))) _
  exact ⟨aux _ _ (fun X => (K X).abs_mean_bound (fun b => (P.menu.unit b).le))
    (fun X => (H X).abs_mean_bound (fun b => (P.menu.unit b).le)),
    fun b => aux _ _
      (fun X => (abs_of_pos ((K X).positive b)).trans_le ((K X).le_one b))
      (fun X => (abs_of_pos ((H X).positive b)).trans_le ((H X).le_one b))⟩

namespace Joint

variable (h : Joint s W V μ K H)

include h

theorem mark_limit :
    Tendsto (fun j => ∫ σ, (Restart.mark (W j) σ - Restart.mark (V j) σ)^2 ∂ν.val.toMeasure)
      atTop (𝓝 (∫ X, ((K X).mean P.menu.mark - (H X).mean P.menu.mark)^2 ∂μ.toMeasure)) :=
  h.both.square_limit h.left h.right P.menu.mark

theorem mass_limit (b : P.menu.A) :
    Tendsto (fun j => ∫ σ, (delta (W j) (V j) 0 b σ)^2 ∂ν.val.toMeasure)
      atTop (𝓝 (∫ X, ((K X).mass b - (H X).mass b)^2 ∂μ.toMeasure)) := by
  let f (a : P.menu.A) : ℝ := if a = b then 1 else 0
  have he (u : Law P.menu.A) : u.mean f = u.mass b := by simp [Law.mean,f]
  simpa only [he,delta] using h.both.square_limit h.left h.right f

theorem eventually_strong (hw : Within P μ K H D) (hd : 0 ≤ D) (he : D < E) :
    ∀ᶠ j in atTop, Strong (W j) (V j) E := by
  have hh := pow_lt_pow_left₀ he hd (by decide : (2:ℕ) ≠ 0)
  filter_upwards [h.mark_limit.eventually_le_const (hw.mark.trans_lt hh),
    eventually_all.mpr (fun b => (h.mass_limit b).eventually_le_const ((hw.mass b).trans_lt hh))]
    with j hm hb
  exact ⟨hm,hb⟩

theorem within (hw : ∀ᶠ j in atTop, Strong (W j) (V j) D) : Within P μ K H D :=
  ⟨le_of_tendsto h.mark_limit (hw.mono fun _ v => v.1), fun b =>
    le_of_tendsto (h.mass_limit b) (hw.mono fun _ v => v.2 b)⟩

theorem contract (h' : Joint t Y Z μ U T) (hw : Within P μ K H D) (hd : 0 ≤ D)
    (hs : ∀ᶠ j in atTop, ∀ {E : ℝ}, 0 < E → Strong (W j) (V j) E →
      Strong (Y j) (Z j) (E/2)) :
    Within P μ U T (D/2) := by
  have hh : ∀ᶠ E in 𝓝[>] D, Within P μ U T (E/2) := by
    filter_upwards [self_mem_nhdsWithin] with E he
    apply h'.within
    filter_upwards [hs,h.eventually_strong hw hd he] with j hj hδ
    exact hj (hd.trans_lt he) hδ
  have ht : Tendsto (fun E : ℝ => (E/2)^2) (𝓝[>] D) (𝓝 ((D/2)^2)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const _).pow _
  exact ⟨ge_of_tendsto ht (hh.mono fun _ v => v.mark),
    fun b => ge_of_tendsto ht (hh.mono fun _ v => v.mass b)⟩

end Joint
end UniqueCFT.Report.Lift
end
