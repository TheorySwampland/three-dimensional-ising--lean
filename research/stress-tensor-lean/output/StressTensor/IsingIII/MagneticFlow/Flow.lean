module

public import StressTensor.IsingIII.MagneticFlow.Word
public import StressTensor.IsingIII.MagneticFlow.Local
public import UniqueCFT.Conformal.Diamond.FlowGenerator
import UniqueCFT.Field.GNS.Parameter

/-! # From a smooth coordinate motion to the magnetic word derivative -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.WardCharge.Observable.Local (LocalOrbits)
open StressTensor.IsingIII.FieldIdentity (LocalWord)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped ContDiff
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {k : Fin 10}

open UniqueCFT.Diamond (WordFlow)

variable (g : WordFlow R) {a : ℝ → ℝ} {L : ℝ → Point 2 → Point 2}
    (hf : ∀ t f x, g.test t f x = a t * f (L t x))
    (h₀ : ∀ x, L 0 x = x) (hL : ContDiff ℝ ∞ (fun z : ℝ × Point 2 => L z.1 z.2))
    (ha : ContDiff ℝ ∞ a) (ha₀ : a 0 = 1)
    (hd : ∀ x, HasDerivAt a ((Δ-3) * Ward.weight k x) 0)
    (hv : ∀ x, HasDerivAt (fun t => L t x) (-Ward.velocity k x) 0)
    (hc : ∀ f, Tendsto (fun t => g.test t f) (𝓝 0) (𝓝 f))

include hf h₀ hL ha ha₀ hd hv hc

/-- The scalar derivative fixes the sign and the density weight.
The same derivative is obtained in the full Schwartz topology. -/
theorem test_quotient (f : RealTest) (hk : HasCompactSupport ⇑f) :
    ∃ b : RealTest, (∀ x, b x = (Δ - 3) * Ward.weight k x * f x -
        fderiv ℝ f x (Ward.velocity k x)) ∧
      Tendsto (fun t : ℝ => t⁻¹ • (g.test t f - f)) (𝓝[≠] 0) (𝓝 b) := by
  obtain ⟨b,_,hb⟩ := g.exists_tangent hf h₀ hL ha hk
  refine ⟨b, ?_, ?_⟩
  · intro x
    have ht := hb 0 x
    rw [g.zero, id_eq] at ht
    have hx := (f.hasFDerivAt (L 0 x)).comp_hasDerivAt 0 (hv x)
    have he := (hd x).mul hx
    simp only [Function.comp_apply, h₀, ha₀, one_mul, map_neg, ← sub_eq_add_neg] at he
    apply ht.unique
    exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => hf t f x)
  have hu : ContDiff ℝ ∞ (fun p : ℝ × Point 2 => g.test p.1 f p.2) := by
    simp only [hf]
    exact (ha.comp contDiff_fst).mul (f.smooth'.comp hL)
  have hh : ContinuousAt (fun t => g.test t b) 0 := by
    simpa only [ContinuousAt, g.zero, id_eq] using hc b
  have hq := GNS.tendsto_parameter_quotient (u := fun t => g.test t f)
    (v := fun t => g.test t b) hu hb hh
  simpa only [g.zero, id_eq] using hq

/-- A smooth pullback on tests gives the whole magnetic action,
including strong derivatives on finite words and a local time buffer. -/
theorem acts_of_flow (U : OneParameterUnitaryGroup (GNS.space R))
    (hu : ∀ t v, U.U t (GNS.vector R v) = GNS.vector R (v.map (g.test t)))
    (hi : ∀ t x, L (-t) (L t x) = x) : Acts R Δ k U := by
  refine ⟨fun t => hu t [], ?_, local_orbits U g.test L a hu hf h₀ hi hL.continuous⟩
  intro n f hcomp
  choose d hd' ht using fun i => test_quotient g hf h₀ hL ha ha₀ hd hv hc (f i) (hcomp i)
  refine ⟨d,hd',?_⟩
  let F (t : ℝ) (i : Fin n) := g.test t (f i)
  have hz : F 0 = f := by funext i; simp only [F,g.zero,id_eq]
  have he := word_derivative R F d 0 (by
    intro i
    rw [hz]
    simp only [sub_zero]
    exact ht i)
  rw [hz] at he
  simp only [hu, List.map_ofFn]
  exact he

end StressTensor.IsingIII.MagneticFlow
