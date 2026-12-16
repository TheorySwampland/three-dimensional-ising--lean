module

public import UniqueCFT.Lattice.Report.Collar.Pins
public import UniqueCFT.Lattice.Transfer.Shell
import Mathlib.Tactic.Ring

/-! Once the pins and the uncovered part of a full cut are known, the
interior test can be replaced by its prediction under the common inner
weight. The remote weight drops out of this prediction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

variable (ν : CriticalState) {A B P S T : Finset Site}
    {X Y G F H : SpinConfiguration → ℝ} {ε : ℝ}

variable {ι : Type*} {I : Finset ι} {L : ι → Finset Site} {e : ι → ℝ}
    {p : SpinConfiguration → ℝ} {η : ℝ}

open Entropy.Transfer (Separates)

lemma cut_predict (h : Separates ν.val S A T)
    (lf : SpinLocal S F) (lg : SpinLocal T G) (lh : SpinLocal A H) :
    (∫ σ, F σ * (G σ * H σ) ∂ν.val.toMeasure) =
      ∫ σ, recordPrediction ν.val S A F σ * (G σ * H σ) ∂ν.val.toMeasure := by
  let f (s : Pattern S) := F (extendSpin S s)
  let g (t : Pattern T) := G (extendSpin T t)
  let u (a : Pattern A) := H (extendSpin A a)
  have hf (σ : SpinConfiguration) : f (readPattern S σ) = F σ := lf.factor σ
  have hg (σ : SpinConfiguration) : g (readPattern T σ) = G σ := lg.factor σ
  have hu (σ : SpinConfiguration) : u (readPattern A σ) = H σ := lh.factor σ
  have h₁ := pattern_triple_integral ν.val S A T (fun a s t => f s * (g t * u a))
  have h₂ := pattern_pair_integral ν.val T A
    (fun a t => recordMean ν.val S A F a * (g t * u a))
  simp only [hf, hg, hu] at h₁
  simp only [hg, hu] at h₂
  unfold recordPrediction
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  apply mul_left_cancel₀ (pattern_positive ν a).ne'
  rw [mul_left_comm _ (pair ν.val T A t a), ← mul_assoc _ (recordMean _ _ _ _ _),
    recordMean_mul_mass, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← mul_assoc, mul_comm _ (triple _ _ _ _), h s a t]
  have hpair : pair ν.val A T a t = pair ν.val T A t a := by rw [pair, pair, Set.inter_comm]
  rw [hpair]
  unfold f
  ring

/-- A conditional signed test in the common interior model. -/
lemma cut_ratio (h : Separates ν.val S B T) (ha : A ⊆ B) (a : Pattern A)
    (lp : SpinLocal S p) (lf : SpinLocal S F) (lg : SpinLocal T G)
    (hp : ∀ σ, 0 ≤ p σ) (hf : ∀ σ, |F σ| ≤ 1) :
    givenPins ν a (fun σ => p σ * G σ) F =
      givenPins ν a (fun σ => p σ * G σ) (contrast ν S B (fun σ => p σ * F σ) p) := by
  let D := contrast ν S B (fun σ => p σ * F σ) p
  have ld : SpinLocal B D := contrast_local _ _ _ _ _
  have hh (σ : SpinConfiguration) : |p σ * F σ| ≤ p σ := by
    rw [abs_mul, abs_of_nonneg (hp σ)]
    exact mul_le_of_le_one_right (hp σ) (hf σ)
  have hx := cut_predict ν h (lp.mul lf) lg ((pin_local a).mono ha)
  have hy := cut_predict ν h lp lg (((pin_local a).mono ha).mul ld)
  rw [givenPins, givenPins, ← pin_test ν a (fun σ => p σ * G σ) F,
    ← pin_test ν a (fun σ => p σ * G σ) (contrast ν S B (fun σ => p σ * F σ) p)]
  congr 1
  calc
    _ = ∫ σ, (p σ * F σ) * (G σ * pin a σ) ∂ν.val.toMeasure :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)
    _ = ∫ σ, recordPrediction ν.val S B (fun σ => p σ * F σ) σ *
        (G σ * pin a σ) ∂ν.val.toMeasure := hx
    _ = ∫ σ, recordPrediction ν.val S B p σ *
        (G σ * (pin a σ * D σ)) ∂ν.val.toMeasure := by
      refine integral_congr_ae (ae_of_all _ fun σ => ?_)
      dsimp only
      rw [← prediction_contrast ν S B hh σ]
      unfold D
      ring
    _ = ∫ σ, p σ * (G σ * (pin a σ * D σ)) ∂ν.val.toMeasure := hy.symm
    _ = ∫ σ, p σ * G σ * (pin a σ * D σ) ∂ν.val.toMeasure :=
      integral_congr_ae (ae_of_all _ fun _ => by ring)

end UniqueCFT.Report.Collar
end
