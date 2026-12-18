module

public import StressTensor.Affine.Padding
public import StressTensor.Affine.Locality.Coupling.Joint
public import UniqueCFT.Conformal.ObservationBoundProjection
public import UniqueCFT.Observation.FiniteDifference.ReportBound

/-! Recover the true pair of Gaussian channels from the larger coupled
experiment. The same map works for both observations. Inactive coordinates
of a zero-strength score are ignored exactly. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation (L2Bound finiteLaw finiteLaw_probability)
open UniqueCFT.Entropy (readPattern cylinder)
open Locality.Coupling (Triple lower lower_apply joint outerSignal)
open StressTensor.Local (Upgrade)

variable {D : Finset Site} {P B T : Finset ↥D} {a b : Site → ℝ}

theorem pattern_preserving (ν : CriticalState) (D : Finset Site) :
    MeasurePreserving (readPattern (stencil D)) ν.val.toMeasure (finiteLaw (prior ν D)) := by
  have he : prior ν D = UniqueCFT.Observation.Spin.mass ν (stencil D) := by
    funext σ
    unfold prior UniqueCFT.Transfer.atom UniqueCFT.Observation.Spin.mass
    congr 1
    ext τ
    exact funext_iff
  rw [he]
  exact UniqueCFT.Observation.Spin.measurePreserving_pattern ν (stencil D)

/-- P is the union of the two true masks. On its complement, the
stronger exterior report already is pure noise. -/
def relay (B P : Finset ↥D) (w : Triple D) : Ward.Noise D :=
  switchPair P (select B w.2 w.1.1, w.1.2)

theorem relay_preserving (B P : Finset ↥D) :
    MeasurePreserving (relay B P) (Locality.Coupling.noise D) (Ward.noise D) := by
  let G := stdGaussian (Space D)
  have hs : MeasurePreserving (fun w : Triple D => ((w.2,w.1.1),w.1.2))
      ((G.prod G).prod G) ((G.prod G).prod G) :=
    (MeasurePreserving.symm _ (measurePreserving_prodAssoc G G G)).comp
      Measure.measurePreserving_swap
  exact (switch_preserving P).comp (((select_preserving B).prod (MeasurePreserving.id G)).comp hs)

/-- At each nonzero model coordinate, the stronger observation is the
original signal on the active set P and pure noise outside it. -/
structure Active (a b : Site → ℝ) (B P T : Finset ↥D) : Prop where
  visible : T ⊆ P
  same : ∀ i ∈ B, i ∈ P → i ∈ T
  strength : ∀ i : ↥D, b i ≠ 0 → a i = if i ∈ P then b i else 0

def supplied (a b : Site → ℝ) (B T : Finset ↥D) (z : Triple D) :=
  select B z.2 (lower a b T z.1)

theorem Active.coordinate (h : Active a b B P T) (σ : State D) (w : Triple D)
    (i : ↥D) (hb : b i ≠ 0) :
    supplied a b B T (joint a B σ w) i =
      select T ((relay B P w).1 + signal D b σ) (relay B P w).2 i := by
  have ha := h.strength i hb
  simp only [supplied,joint,Norm.innerSignal,outerSignal,lower_apply,relay,switchPair,
    select_apply, PiLp.add_apply,signal,UniqueCFT.Transfer.record,rawSignal,
    Upgrade.gain,Upgrade.ratio,Amplified.mask_apply,ha]
  by_cases hi : i ∈ T
  · have hp := h.visible hi
    by_cases he : i ∈ B <;> simp [hi,hp,he,hb,add_comm]
  by_cases hp : i ∈ P
  · have he : i ∉ B := fun e => hi (h.same i e hp)
    simp [hi,hp,he,hb]
  by_cases he : i ∈ B <;> simp [hi,hp,he]

theorem Active.score (h : Active a b B P T) (ν : CriticalState) (u : Site → Point 2)
    (γ : Site → ℝ) (σ : State D) (w : Triple D) :
    score ν D b u γ (supplied a b B T (joint a B σ w)) =
      sampleScore ν D b u γ T σ (relay B P w) :=
  score_congr ν b u γ (h.coordinate σ w)

theorem sampleScore_measurable (ν : CriticalState) (b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ) (T : Finset ↥D) :
    Measurable (fun z : Sample D => sampleScore ν D b u γ T z.1 z.2) := by
  unfold sampleScore
  simp only [select_shift]
  exact (score_continuous _ _ _ _ _).measurable.comp
    (((select_preserving T).measurable.comp measurable_snd).add
      ((measurable_of_finite (fun σ => select T (signal D b σ) 0)).comp measurable_fst))

end StressTensor.Affine
end
