module

public import StressTensor.Primary.Rotation.Wave
public import StressTensor.Local.Grid.Double.Splice
public import StressTensor.Ward.Coupling

/-! Change the two Gaussian coordinates before integrating the spin
pattern. In these coordinates the log derivative reads the first
channel and the full magnetic polynomial reads the spliced channel. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ γ r : ℝ} {M : ℕ} {f : RealTest} {A : Tensor}

open Grid.Double (E H U lift Common left right first last reference pure p q)

open Grid.Double (splice read_splice spliced)

variable {D : Finset Site} (T : Finset ↥D)

def exchange (w : Ward.Noise D) : E D := WithLp.toLp 2 (switchPair T w)

theorem exchange_law : MeasurePreserving (exchange T) (Ward.noise D) (pure D) := by
  have hs : MeasurePreserving (MeasurableEquiv.toLp 2 (Space D × Space D)).symm
      (pure D) (Ward.noise D) :=
    Gaussian.measurePreserving_split (LinearIsometryEquiv.refl ℝ (E D))
  exact (MeasurePreserving.symm _ hs).comp (switch_preserving T)

theorem exchange_fst (x : Space D) (w : Ward.Noise D) :
    (exchange T w + splice T x).fst = select T (w.1+x) w.2 := (select_shift T x w).symm

theorem exchange_read (x : Space D) (w : Ward.Noise D) :
    readProjection (splice T) (exchange T w + splice T x) = w.1+x := by
  rw [map_add,readProjection_apply,read_splice]
  exact congrArg (· + x) (select_twice T w.1 w.2)

theorem first_preserving (D : Finset Site) :
    MeasurePreserving (fun y : E D => y.fst) (pure D) (stdGaussian (Space D)) :=
  Gaussian.measurePreserving_split_fst (LinearIsometryEquiv.refl ℝ (E D))

/-- A fixed magnetic polynomial may overlap the entire score support. -/
theorem integral_spliced (ν : CriticalState) (s : ℕ) (A : Tensor) (γ : ℝ)
    (F : Space D → ℝ) (hm : Measurable F)
    (hi : ∀ x : Space D, MemLp (fun y => F (y+x)) 2 (stdGaussian (Space D))) :
    (∫ σ, ∫ w, response ν A γ s D (report D (strength ν s) T σ w) *
      F (w.1 + rawSignal D (strength ν s) σ) ∂Ward.noise D ∂ν.val.toMeasure) =
      ∫ y, doubleScore ν A γ s D y * (q ν s T y * F (readProjection (splice T) y))
        ∂pure D := by
  let Y := splice T ∘ signal D (strength ν s)
  let G (y : E D) := doubleScore ν A γ s D y * F (readProjection (splice T) y)
  have hr := measurePreserving_readProjection (splice T)
  have hs : Measurable (response ν A γ s D) :=
    (score_continuous ν D (strength ν s) (velocity A 0) (fun _ => γ)).measurable
  have hg : Measurable G :=
    (hs.comp (first_preserving D).measurable).mul (hm.comp hr.measurable)
  have hG (i : State D) : Integrable (fun y => G (y + Y i)) (pure D) := by
    have h₁ := (score_shift ν D (strength ν s) (velocity A 0) (fun _ => γ) (Y i).fst
      ).comp_measurePreserving (first_preserving D)
    have h₂ := (hi (readProjection (splice T) (Y i))).comp_measurePreserving hr
    simp only [G,map_add]
    exact h₁.integrable_mul h₂
  have hp := prior_nonneg ν D
  have ht := prior_total ν D
  have hx := integral_report (prior ν D) Y hp ht G hg hG
  rw [reportLaw, (isDensity (prior ν D) Y hp ht).integral_densityMeasure] at hx
  have hu := integral_state ν D (fun i => ∫ y, G (y + Y i) ∂pure D)
  refine Eq.trans ?_ ((hu.trans hx.symm).trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    simp only [Y,Function.comp_apply,signal_read]
    let x := rawSignal D (strength ν s) σ
    have hw := integral_pull (exchange_law T) (f := fun y => G (y + splice T x))
      (hg.comp (measurable_id.add measurable_const)).aestronglyMeasurable
    simp only [G,doubleScore,exchange_fst,exchange_read] at hw
    exact hw
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only [G,Y]
  rw [spliced,mul_left_comm]

end StressTensor.Primary.Rotation
end
