module

public import UniqueCFT.Lattice.Report.Lift.Push
import Mathlib.Tactic.Linarith

/-! Quadratic distances of the updated rows are exactly the limits
of the corresponding microscopic distances, with each gain taken
at its own incoming state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Response.Block Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {μ : FieldLaw} {K H : Kernel P.menu.A}
    {W V : ∀ j, Allowed P (s j)} {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {Δ r R : ℝ} {Y Z : ∀ j, Allowed P (s j*n)}

private def pay (D : Step P n w a) (f : P.menu.A → ℝ)
    (x : Table n P.menu.A) (u : ℝ) := (D.rule.block n u P.menu.mark x).mean f

private theorem pay_continuous (D : Step P n w a) (f : P.menu.A → ℝ) (x : Table n P.menu.A) :
    Continuous (pay D f x) := by
  refine continuous_finsetSum _ fun b _ => Continuous.mul ?_ continuous_const
  exact continuous_iff_continuousAt.mpr fun t =>
    (block_differentiable (i := D.slot) n t b x).continuousAt

private theorem pays {s : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)}
    (h : D.Realized W Y) (f : P.menu.A → ℝ) (σ : SpinConfiguration) :
    ((Y.copies 0).kernel σ).mean f =
      ((entries W.copies n).kernel σ).mean (fun x => pay D f x (D.parameter s W)) := by
  rw [Restart.follows_kernel h.1,h.2,Formula.effective,Law.bind_mean]
  rfl

private theorem paid (D : Step P n w a) (μ : FieldLaw) (K : Kernel P.menu.A)
    (Δ : ℝ) (f : P.menu.A → ℝ) (X : TemperedField) :
    (step D μ Δ K X).mean f =
      (product K n (fine n D.positive Δ X)).mean (fun x => pay D f x (setting D μ K)) := by
  rw [step,after,Law.bind_mean]
  rfl

theorem Paired.output_product (h : Paired s W V μ K H)
    (hy : ∀ j, D.Realized (W j) (Y j)) (hz : ∀ j, D.Realized (V j) (Z j))
    (hK : Local K r) (hH : Local H R) (hs : IsScaleCovariant μ Δ) (f : P.menu.A → ℝ) :
    Tendsto (fun j => ∫ σ, (((Y j).copies 0).kernel σ).mean f *
      (((Z j).copies 0).kernel σ).mean f ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, (step D μ Δ K X).mean f * (step D μ Δ H X).mean f ∂μ.toMeasure)) := by
  simp_rw [fun j => pays (hy j) f,fun j => pays (hz j) f,paid D μ K Δ f,paid D μ H Δ f,
    ← Law.pair_factor]
  exact h.push hs hK hH D.positive (fun x =>
    (((pay_continuous D f x.1).tendsto _).comp (h.mixed.setting_limit D)).mul
      (((pay_continuous D f x.2).tendsto _).comp (h.symm.mixed.setting_limit D)))

private theorem pushed_product_integrable (D : Step P n w a)
    (hK : Local K r) (hH : Local H R) (μ : FieldLaw) (Δ : ℝ) (f : P.menu.A → ℝ) :
    Integrable (fun X => (step D μ Δ K X).mean f * (step D μ Δ H X).mean f) μ.toMeasure := by
  simp_rw [paid D μ K Δ f,paid D μ H Δ f,← Law.pair_factor]
  apply integrable_finsetSum
  intro x _
  apply Integrable.mul_const
  have hm := ((hK.product_measurable x.1).mul
    (hH.product_measurable x.2)).comp (fine_continuous n D.positive Δ).measurable
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  refine .of_forall fun X => ?_
  change ‖((product K n (fine n D.positive Δ X)).pair
    (product H n (fine n D.positive Δ X))).mass x‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_pos (Law.positive _ _)]
  exact Law.le_one _ _

theorem Joint.step_square (h : Joint s W V μ K H)
    (hy : ∀ j, D.Realized (W j) (Y j)) (hz : ∀ j, D.Realized (V j) (Z j))
    (hK : Local K r) (hH : Local H R) (hs : IsScaleCovariant μ Δ) (f : P.menu.A → ℝ) :
    Tendsto (fun j => ∫ σ, ((((Y j).copies 0).kernel σ).mean f -
      (((Z j).copies 0).kernel σ).mean f)^2 ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, ((step D μ Δ K X).mean f - (step D μ Δ H X).mean f)^2 ∂μ.toMeasure)) := by
  rw [Paired.square_eq (pushed_product_integrable D hK hK μ Δ f)
    (pushed_product_integrable D hK hH μ Δ f) (pushed_product_integrable D hH hH μ Δ f)]
  apply (((h.left.output_product hy hy hK hK hs f).sub
    ((h.both.output_product hy hz hK hH hs f).const_mul 2)).add
      (h.right.output_product hz hz hH hH hs f)).congr'
  filter_upwards with j
  symm
  have hi (U V : Instrument P.menu.A) :
      Integrable (fun σ => (U.kernel σ).mean f * (V.kernel σ).mean f) ν.val.toMeasure := by
    simp_rw [← Law.pair_factor]
    exact ((U.together V).mean_local _).integrable ν.val
  exact Paired.square_eq (hi _ _) (hi _ _) (hi _ _)

theorem Joint.step_within (h : Joint s W V μ K H)
    (hy : ∀ j, D.Realized (W j) (Y j)) (hz : ∀ j, D.Realized (V j) (Z j))
    (hK : Local K r) (hH : Local H R) (hs : IsScaleCovariant μ Δ) {d : ℝ}
    (hu : ∀ᶠ j in atTop, Restart.Strong (Y j) (Z j) d) :
    Within P μ (step D μ Δ K) (step D μ Δ H) d := by
  refine ⟨le_of_tendsto (h.step_square hy hz hK hH hs P.menu.mark) (hu.mono fun _ v => v.1),?_⟩
  intro b
  let f (a : P.menu.A) : ℝ := if a = b then 1 else 0
  have he (u : Law P.menu.A) : u.mean f = u.mass b := by simp [Law.mean,f]
  have ht := h.step_square hy hz hK hH hs f
  simp only [he] at ht
  exact le_of_tendsto ht (hu.mono fun _ v => v.2 b)

theorem Sound.contract {good : ℕ → Prop} (h : Sound D μ Δ good)
    {K H : Kernel P.menu.A} {d : ℝ} (hK : Eligible P D.slot μ K) (hH : Eligible P D.slot μ H)
    (hw : Within P μ K H d) (hd : 0 ≤ d) :
    Within P μ (step D μ Δ K) (step D μ Δ H) (d/2) := by
  obtain ⟨s,W,V,_,hh,ha⟩ := h.inputs hK hH
  choose Y hy using fun j => h.advance (ha j).1 (ha j).2 (W j)
  choose Z hz using fun j => h.advance (ha j).1 (ha j).2 (V j)
  have hx : ∀ᶠ e in 𝓝[>] d, Within P μ (step D μ Δ K) (step D μ Δ H) (e/2) := by
    filter_upwards [self_mem_nhdsWithin] with e he
    apply hh.step_within hy hz hK.support hH.support h.scale
    filter_upwards [hh.eventually_strong hw hd he] with j hj
    exact h.contraction.strong (ha j).1 (ha j).2 (hy j).1 (hz j).1 (hy j).2 (hz j).2
      hj (hd.trans_lt he)
  have ht : Tendsto (fun e : ℝ => (e/2)^2) (𝓝[>] d) (𝓝 ((d/2)^2)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).div_const _).pow _
  exact ⟨ge_of_tendsto ht (hx.mono fun _ v => v.mark),
    fun b => ge_of_tendsto ht (hx.mono fun _ v => v.mass b)⟩

end UniqueCFT.Report.Lift
end
