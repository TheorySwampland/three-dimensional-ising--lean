module

public import UniqueCFT.Lattice.Erasure.Covariance
public import UniqueCFT.Observation.Erasure.Mass

/-! Two opposite terminal conditions under the same external record and
the same batch of Gaussian observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation RandomCurrent MeasureTheory ProbabilityTheory Filter
open IsingI.Harnack (coupling)
open scoped RealInnerProductSpace

variable {B V : Type*} [MeasurableSpace B] [Fintype V] [DecidableEq V]
    (J : V → V → ℝ) (x : V) {H : B → V → ℝ}
    (mH : ∀ i, Measurable fun b => H b i)

include mH

omit [DecidableEq V] in
theorem measurable_mass (σ : V → Bool) :
    Measurable (fun b => DSS.mass J (H b) σ) := by
  unfold DSS.mass DSS.hamiltonian
  exact (measurable_const.add (Finset.measurable_sum _ fun i _ =>
    (mH i).mul_const _)).exp

omit [DecidableEq V] in
theorem measurable_pinMass (a : Bool) (σ : V → Bool) :
    Measurable (fun b => pinMass J (H b) x a σ) := by
  unfold pinMass
  split <;> first | exact measurable_mass J mH σ | exact measurable_const

theorem measurable_pinPart (a : Bool) :
    Measurable (fun b => pinPart J (H b) x a) :=
  Finset.measurable_fun_sum _ fun σ _ => measurable_pinMass J x mH a σ

theorem measurable_pinnedLaw (a : Bool) (σ : V → Bool) :
    Measurable (fun b => pinnedLaw J (H b) x a σ) :=
  (measurable_pinMass J x mH a σ).div (measurable_pinPart J x mH a)

theorem measurable_pinProb (a : Bool) :
    Measurable (fun b => pinProb J (H b) x a) :=
  (measurable_pinPart J x mH a).div
    (Finset.measurable_fun_sum _ fun σ _ => measurable_mass J mH σ)

omit mH

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ι → V) (w : ι → E)

/-- Two finite pinned laws, sharing both the initial field and the readout. -/
def pinnedExperiment (H : B → V → ℝ) (mH : ∀ i, Measurable fun b => H b i) :
    Experiment B (V → Bool) (V → Bool) E where
  P b := pinnedLaw J (H b) x true
  Q b := pinnedLaw J (H b) x false
  S := Signal.linear w (Gibbs.spin r)
  T := Signal.linear w (Gibbs.spin r)
  mP := measurable_pinnedLaw J x mH true
  mQ := measurable_pinnedLaw J x mH false
  hP b := pinnedLaw_nonneg J (H b) x true
  hQ b := pinnedLaw_nonneg J (H b) x false
  sP b := pinnedLaw_sum J (H b) x true
  sQ b := pinnedLaw_sum J (H b) x false

/-- The external field after the local likelihood update. -/
def updated (H : B → V → ℝ) (r : ι → V) (w : ι → E) (z : B × E) : V → ℝ :=
  H z.1 + Gibbs.field r w z.2

variable {w}

include mH

theorem pinned_erased (W : (V → Bool) → (V → Bool) → ℝ) (b : B) :
    (pinnedExperiment J x r w H mH).erased W b = opposite J (H b) x W := rfl

theorem pinned_full (hw : Signal.Orthogonal w)
    (W : (V → Bool) → (V → Bool) → ℝ) (z : B × E) :
    (pinnedExperiment J x r w H mH).full W z = opposite J (updated H r w z) x W := by
  simp only [pinnedExperiment, Experiment.full, Mixture.replica, pinnedLaw_posterior _ _ _ _ _ hw]
  rfl

variable [MeasurableSpace E] [BorelSpace E]

omit [Fintype V] [DecidableEq V] in
theorem measurable_updated (w : ι → E) (i : V) :
    Measurable (fun z => updated H r w z i) := by
  refine ((mH i).comp measurable_fst).add ?_
  unfold Gibbs.field
  refine Finset.measurable_sum _ fun j _ => ?_
  split
  · exact (innerSL ℝ (w j)).continuous.measurable.comp measurable_snd
  · exact measurable_const

end UniqueCFT.Erasure
end
