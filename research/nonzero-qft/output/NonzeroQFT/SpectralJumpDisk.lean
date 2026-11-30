module

public import NonzeroQFT.SpectralJumpDelay
public import NonzeroQFT.SpectralDisk
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Spectral gap from a disk continuation

An analytic disk extension of the real-frequency transform identifies both
Cauchy branches. A strictly positive energy floor then turns the interval gap
into a support inequality.
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory Set

namespace NonzeroQFT

/-- Real-frequency agreement identifies the two analytic branches separately. -/
theorem eqOn_disk_offAxis_of_realTrace {F G : ℂ → ℂ} {p : ℝ}
    (hF : DifferentiableOn ℂ F (Metric.ball 0 p))
    (hG : DifferentiableOn ℂ G {q | q.re ≠ 0})
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 → F t = G t) :
    EqOn F G (Metric.ball 0 p ∩ {q | q.re ≠ 0}) := by
  have hpos := eqOn_halfDisk_of_realTrace (I := Ioi 0)
    isOpen_Ioi (convex_Ioi 0) hF
    (hG.mono fun q hq => (mem_Ioi.mp hq).ne')
    (fun t ht htp => htrace t ht (mem_Ioi.mp htp).ne')
  have hneg := eqOn_halfDisk_of_realTrace (I := Iio 0)
    isOpen_Iio (convex_Iio 0) hF
    (hG.mono fun q hq => (mem_Iio.mp hq).ne)
    (fun t ht htn => htrace t ht (mem_Iio.mp htn).ne)
  intro q hq
  rcases lt_or_gt_of_ne hq.2 with h | h
  · exact hneg ⟨hq.1, h⟩
  · exact hpos ⟨hq.1, h⟩

/-- A disk continuation of the real trace excludes energies below its radius
when the upper-half-disk branch has a positive Cauchy term with a nonvanishing
weight. The continuous remainder can contain other reflected transforms. -/
theorem support_Ici_of_weighted_spectralCauchy_disk {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F G W w : ℂ → ℂ} {p m : ℝ} (hm : 0 < m) (hμ : μ.support ⊆ Ici m)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 p))
    (hG : DifferentiableOn ℂ G {q | q.re ≠ 0})
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 → F t = G t)
    (hW : ContinuousOn W (Metric.ball 0 p ∩ {q | 0 < q.im}))
    (hw : ContinuousOn w (Metric.ball 0 p ∩ {q | 0 < q.im}))
    (hw_ne : ∀ q ∈ Metric.ball 0 p ∩ {q | 0 < q.im}, w q ≠ 0)
    (hupper : EqOn G (fun q => W q + w q * spectralCauchyTransform μ q)
      ((Metric.ball 0 p ∩ {q | 0 < q.im}) ∩ {q | q.re ≠ 0})) :
    μ.support ⊆ Ici p := by
  let V : Set ℂ := Metric.ball 0 p ∩ {q | 0 < q.im}
  have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hinterval : ∀ t ∈ Ioo 0 p, (t : ℂ) * I ∈ V := by
    intro t ht
    exact ⟨by simpa [Metric.mem_ball, norm_mul, Complex.norm_real, abs_of_pos ht.1] using ht.2,
      by simpa [Complex.mul_im] using ht.1⟩
  have heq := eqOn_disk_offAxis_of_realTrace hF hG htrace
  have hgap := measure_Ioo_eq_zero_of_weighted_spectralCauchy_extension hV hinterval
    (hF.continuousOn.mono inter_subset_left) hW hw hw_ne
    (fun q hq => (heq ⟨hq.1.1, hq.2⟩).trans (hupper hq))
  intro t ht
  exact le_of_not_gt fun htp =>
    Measure.subset_compl_support_of_isOpen isOpen_Ioo hgap
      ⟨hm.trans_le (hμ ht), htp⟩ ht

/-- A disk continuation of the real trace of a delayed spectral transform
upgrades a positive energy floor to support above the disk radius. -/
theorem support_Ici_of_delayed_spectralCauchy_disk {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F W : ℂ → ℂ} {p m A : ℝ}
    (hm : 0 < m) (hμ : μ.support ⊆ Ici m) (hν : ν.support ⊆ Ici 0)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 p)) (hW : AnalyticOn ℂ W univ)
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 →
      F (t : ℂ) = W (t : ℂ) + exp (-(I * (t : ℂ) * (A : ℂ))) * spectralCauchyTransform μ t +
        exp (I * (t : ℂ) * (A : ℂ)) * spectralCauchyTransform ν (-(t : ℂ))) :
    μ.support ⊆ Ici p := by
  let U : Set ℂ := {q | q.re ≠ 0}
  have hU : IsOpen U := (isOpen_ne (x := (0 : ℝ))).preimage continuous_re
  have hA : AnalyticOn ℂ (fun q : ℂ => I * q * (A : ℂ)) U :=
    (analyticOn_const.mul analyticOn_id).mul analyticOn_const
  have hν' : AnalyticOn ℂ (fun q => spectralCauchyTransform ν (-q)) U :=
    AnalyticOn.comp (f := spectralCauchyTransform ν) (g := fun q : ℂ => -q)
      spectralCauchyTransform_analyticOn_offAxis analyticOn_id.neg (fun q hq => by
        change q.re ≠ 0 at hq
        simpa using hq)
  let G (q : ℂ) := W q + exp (-(I * q * (A : ℂ))) * spectralCauchyTransform μ q +
    exp (I * q * (A : ℂ)) * spectralCauchyTransform ν (-q)
  have hG : AnalyticOn ℂ G U :=
    ((hW.mono (subset_univ _)).add (hA.neg.cexp.mul
      spectralCauchyTransform_analyticOn_offAxis)).add (hA.cexp.mul hν')
  have hgap : μ (Ioo 0 p) = 0 := by
    apply measure_Ioo_eq_zero_of_delayed_spectralCauchy_extension le_rfl hν Metric.isOpen_ball
      (fun t ht => ?_) ((hF.analyticOnNhd Metric.isOpen_ball).analyticOn)
      (hW.mono (subset_univ _)) (eqOn_disk_offAxis_of_realTrace hF
        ((analyticOn_iff_differentiableOn hU).mp hG) htrace)
    simpa [Metric.mem_ball, norm_mul, Complex.norm_real, abs_of_pos ht.1] using ht.2
  intro t ht
  exact le_of_not_gt fun htp =>
    Measure.subset_compl_support_of_isOpen isOpen_Ioo hgap
      ⟨hm.trans_le (hμ ht), htp⟩ ht

/-- The diagonal frequency wedge gives the disk continuation in the
coordinate spectral bound of the rotation audit. -/
theorem support_Ici_of_delayed_spectralCauchy_wedge {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {F : ℂ × ℂ → ℂ} {W : ℂ → ℂ} {p m A : ℝ}
    (hp : 0 < p) (hm : 0 < m) (hμ : μ.support ⊆ Ici m) (hν : ν.support ⊆ Ici 0)
    (hF : DifferentiableOn ℂ F spectralFrequencyWedge) (hW : AnalyticOn ℂ W univ)
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 →
      F (spectralDiagonalPair p (t : ℂ)) =
        W (t : ℂ) + exp (-(I * (t : ℂ) * (A : ℂ))) * spectralCauchyTransform μ t +
          exp (I * (t : ℂ) * (A : ℂ)) * spectralCauchyTransform ν (-(t : ℂ))) :
    μ.support ⊆ Ici p :=
  support_Ici_of_delayed_spectralCauchy_disk hm hμ hν
    (differentiableOn_spectralDiagonalPair hF hp) hW htrace

end NonzeroQFT
