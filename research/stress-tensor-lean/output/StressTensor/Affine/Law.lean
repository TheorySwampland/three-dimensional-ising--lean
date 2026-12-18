module

public import StressTensor.Affine.Cell
public import StressTensor.Local.Cell
public import UniqueCFT.Observation.FiniteDifference.Report

/-! An explicit sample space for a lattice report. The visible signal is
a projection, whereas the model in the score still uses the entire box.
The two Gaussian copies are independent of the actual spin marginal. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTModel.Ising3D
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open UniqueCFT.Entropy (readPattern)
open scoped RealInnerProductSpace

abbrev Sample (D : Finset Site) := State D × Space D × Space D

variable {ι : Type*} [DecidableEq ι] (ν : CriticalState) (D : Finset Site)
    (b : Site → ℝ) (u : Site → Point 2) (γ : Site → ℝ) (label : ↥D → ι)

/-- Ordered coupling of the finite restriction and the two Gaussian noises. -/
def law : Measure (Sample D) :=
  (finiteLaw (prior ν D)).prod ((stdGaussian (Space D)).prod (stdGaussian (Space D)))

instance probability_law : IsProbabilityMeasure (law ν D) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  unfold law
  infer_instance

def Y (A : Finset ι) (x : Sample D) : Space D :=
  select (visible D label A) (x.2.1 + signal D b x.1) x.2.2

theorem Y_report (A : Finset ι) (σ : SpinConfiguration) (w : Space D × Space D) :
    Y D b label A (readPattern (stencil D) σ, w) = report D b (visible D label A) σ w := by
  simp only [Y, report, signal_read]

theorem Y_empty : Y D b label ∅ = fun x => x.2.2 := by
  funext x
  ext
  simp [Y, visible_empty]

theorem Y_full [Fintype ι] : Y D b label Finset.univ = fun x => x.2.1 + signal D b x.1 := by
  funext x
  ext
  simp [Y, visible_full]

def maskedSignal (A : Finset ι) (x : State D) : Space D :=
  select (visible D label A) (signal D b x) 0

theorem Y_preserving (A : Finset ι) :
    MeasurePreserving (Y D b label A) (law ν D)
      (Local.reportLaw (prior ν D) (maskedSignal D b label A)) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  have he : Y D b label A = fun x : Sample D =>
      maskedSignal D b label A x.1 + select (visible D label A) x.2.1 x.2.2 := by
    funext x
    rw [Y, maskedSignal]

    exact (select_shift (visible D label A) (signal D b x.1) x.2).trans (add_comm _ _)
  rw [he]
  exact (UniqueCFT.Observation.Mixture.measurePreserving_report _ _ (prior_nonneg ν D)).comp
    ((MeasurePreserving.id _).prod (select_preserving _))

theorem Y_score_lp (A : Finset ι) :
    MemLp (fun x => score ν D b u γ (Y D b label A x)) 2 (law ν D) :=
  (Local.memLp_report (prior ν D) (maskedSignal D b label A)
    (prior_nonneg ν D) (prior_total ν D) _ (score_continuous ν D b u γ).measurable
    (fun _ => score_shift ν D b u γ _)).comp_measurePreserving (Y_preserving ν D b label A)

variable [Fintype ι]

theorem full_preserving :
    MeasurePreserving (Y D b label Finset.univ) (law ν D)
      (Local.reportLaw (prior ν D) (signal D b)) := by
  have he : maskedSignal D b label Finset.univ = signal D b := by
    funext x
    ext
    simp [maskedSignal, visible_full]
  rw [← he]
  exact Y_preserving ν D b label _

theorem empty_full_independent :
    IndepFun (Y D b label ∅) (Y D b label Finset.univ) (law ν D) := by
  let := finiteLaw_probability (prior_nonneg ν D) (prior_total ν D)
  let P := finiteLaw (prior ν D)
  let G := stdGaussian (Space D)
  let f (x : State D × Space D) := x.2 + signal D b x.1
  have hf : Measurable f := measurable_snd.add ((measurable_of_finite _).comp measurable_fst)
  have ha := measurePreserving_prodAssoc P G G
  rw [Y_empty, Y_full, law, ← ha.map_eq, indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hg : Measurable (fun x : Sample D => x.2.1 + signal D b x.1) :=
    (measurable_fst.comp measurable_snd).add ((measurable_of_finite _).comp measurable_fst)
  have he : Measurable (fun x : Sample D => x.2.2) := measurable_snd.comp measurable_snd
  rw [Measure.map_apply ha.measurable ((he hs).inter (hg ht)),
    Measure.map_apply ha.measurable (he hs),
    Measure.map_apply ha.measurable (hg ht), Set.preimage_inter]
  exact (indepFun_prod (μ := P.prod G) (ν := G) hf measurable_id).symm.measure_inter_preimage_eq_mul
    s t hs ht

end StressTensor.Affine
end
