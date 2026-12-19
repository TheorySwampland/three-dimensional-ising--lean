module

public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Local
public import StressTensor.IsingIII.RadialSpin.Odd.Field
import Mathlib.Tactic.Ring

/-! Moments of a radial field against arbitrary ambient readings. The
two tests enter continuously through their L² norms. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {χ : RealTest} {w : Point 2 → ℝ}

theorem moment_integrable (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (i j : Fin 3) (F G : Ambient μ) :
    Integrable (fun x => bind (insertAt hμ hs d (J i j) x s) F G * (w x * partialTest i χ x))
      volume :=
  ((bind_insert_continuous hμ hs (hJ i j) s F G).mul
    (hw.mul (partialTest i χ).continuous)).integrable_of_hasCompactSupport
      (Ward.partial_compact i hχ).mul_left.mul_left

theorem moment_swap (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ) (χ : RealTest)
    (F G : Ambient μ) (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hs d J s χ F G w j = moment hμ hs d J s χ G F w j := by
  unfold moment
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [bind_swap (insert_bounded hμ hs (hJ i j) x s)]

theorem moment_add_right (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (j : Fin 3) (F G G' : Ambient μ) :
    moment hμ hs d J s χ F (G + G') w j =
      moment hμ hs d J s χ F G w j + moment hμ hs d J s χ F G' w j := by
  unfold moment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bind_add_right, add_mul]
  exact integral_add (moment_integrable hμ hs hJ s hχ hw i j F G)
    (moment_integrable hμ hs hJ s hχ hw i j F G')

theorem moment_add_left (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (j : Fin 3) (F F' G : Ambient μ) :
    moment hμ hs d J s χ (F + F') G w j =
      moment hμ hs d J s χ F G w j + moment hμ hs d J s χ F' G w j := by
  rw [moment_swap hμ hs hJ, moment_add_right hμ hs hJ s hχ hw,
    moment_swap hμ hs hJ s χ G F, moment_swap hμ hs hJ s χ G F']

theorem moment_smul_right (d : ℝ) (J : Field μ) (s : ℝ) (χ : RealTest)
    (w : Point 2 → ℝ) (j : Fin 3) (c : ℝ) (F G : Ambient μ) :
    moment hμ hs d J s χ F (c • G) w j = c * moment hμ hs d J s χ F G w j := by
  unfold moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  simp only [bind_smul_right, mul_assoc]

theorem moment_smul_left (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ) (χ : RealTest)
    (w : Point 2 → ℝ) (j : Fin 3) (c : ℝ) (F G : Ambient μ) :
    moment hμ hs d J s χ (c • F) G w j = c * moment hμ hs d J s χ F G w j := by
  rw [moment_swap hμ hs hJ, moment_smul_right, moment_swap hμ hs hJ s χ G F]

theorem moment_bound (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (j : Fin 3) :
    ∃ C : ℝ, ∀ F G : Ambient μ, ‖moment hμ hs d J s χ F G w j‖ ≤ C * ‖F‖ * ‖G‖ := by
  choose A _ hA using fun i => insert_bound hμ hs (hJ i j) s
  refine ⟨∑ i, A i * ∫ x, |w x * partialTest i χ x|, fun F G => ?_⟩
  unfold moment
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hi : Integrable (fun x => w x * partialTest i χ x) volume :=
    (hw.mul (partialTest i χ).continuous).integrable_of_hasCompactSupport
      (Ward.partial_compact i hχ).mul_left
  refine le_trans (norm_integral_le_of_norm_le
    (hi.abs.const_mul (A i * ‖F‖ * ‖G‖)) (.of_forall fun x => ?_)) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (bind_abs_le (hA i x) F G) (abs_nonneg _)
  rw [integral_const_mul]
  exact le_of_eq (by ring)

/-- A single component of the weighted flux as a continuous bilinear form. -/
def momentMap (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (j : Fin 3) :
    Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ :=
  let L := LinearMap.mk₂ ℝ (fun F G => moment hμ hs d J s χ F G w j)
    (moment_add_left hμ hs hJ s hχ hw j) (moment_smul_left hμ hs hJ s χ w j)
    (moment_add_right hμ hs hJ s hχ hw j) (moment_smul_right hμ hs d J s χ w j)
  let hb := moment_bound hμ hs hJ s hχ hw j
  L.mkContinuous₂ (Classical.choose hb) (Classical.choose_spec hb)

theorem momentMap_apply (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (hw : Continuous w) (j : Fin 3) (F G : Ambient μ) :
    momentMap hμ hs hJ s hχ hw j F G = moment hμ hs d J s χ F G w j := rfl

end StressTensor.IsingIII.RadialSpin.Odd
end
