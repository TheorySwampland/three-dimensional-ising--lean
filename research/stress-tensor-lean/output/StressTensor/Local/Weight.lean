module

public import StressTensor.Local.Screen.Basic
public import StressTensor.Local.Posterior
public import StressTensor.Affine.Score
public import UniqueCFT.Lattice.Mixing.GermMoment
public import UniqueCFT.Lattice.Transfer.Odds
public import UniqueCFT.Analysis.OddsDensity
import Mathlib.Tactic.Ring

/-! Keep the observable outside the observed box. Compressing it onto
the spin stencil preserves every mixed pairing with the likelihood. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open QFTModel.Ising3D QFTInfra.Foundation MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Mixing UniqueCFT.Observation
open UniqueCFT.Entropy.Transfer (pair sum_pair row_pair col_pair integral_test row col)
open UniqueCFT.Transfer (record integral_record)
open StressTensor.Affine (Space State prior signal direction stencil)

variable {ν : CriticalState} {D T : Finset Site}
  {G : SpinConfiguration → ℝ} {C : ℝ}

/-- No dependence on the smallest probability of an exterior event. -/
theorem integral_mul_le (h : CrossRatioBound (pair ν.val D T) C)
    {L : SpinConfiguration → ℝ} (hl : SpinLocal D L) (hg : SpinLocal T G)
    (hp : ∀ σ, 0 ≤ L σ) :
    (∫ σ, |G σ| * L σ ∂ν.val.toMeasure) ≤
      C * (∫ σ, L σ ∂ν.val.toMeasure) * (∫ σ, |G σ| ∂ν.val.toMeasure) := by
  let g := record (R := T) G
  let f := record (R := D) L
  have hu (σ) : g (readPattern T σ) = G σ := hg.factor σ
  have hv (σ) : f (readPattern D σ) = L σ := hl.factor σ
  have hj := integral_test ν.val D T (fun a t => |g t| * f a)
  have hi := integral_record ν D f
  have ht := integral_record ν T (fun t => |g t|)
  simp only [hu, hv] at hj hi ht
  rw [hj, hi, ht, Finset.mul_sum _ _ C, Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ => ?_
  have he := h.entry_upper x t
  rw [sum_pair, mul_one] at he
  change pair ν.val D T x t ≤ C * (row (pair ν.val D T) x * col (pair ν.val D T) t) at he
  rw [row_pair, col_pair] at he
  have hh := mul_le_mul_of_nonneg_right he (mul_nonneg (abs_nonneg (g t)) (hp (extendSpin D x)))
  exact hh.trans_eq (by change C * (_ * _) * (|g t| * f x) = _; unfold UniqueCFT.Transfer.atom; ring)

variable (ν D T G)

/-- Conditional spin average of an arbitrary finite observable. -/
def projected : State D → ℝ := recordMean ν.val T (stencil D) G

variable {ν D T G}

theorem integrated_prior (hg : SpinLocal T G) (D : Finset Site) (f : State D → ℝ) :
    (∫ σ, G σ * f (readPattern (stencil D) σ) ∂ν.val.toMeasure) =
      ∑ i, prior ν D i * (projected ν D T G i * f i) := by
  rw [← recordPrediction_pair ν.val hg (show SpinLocal (stencil D)
    (fun σ => f (readPattern (stencil D) σ)) from fun σ τ e =>
      congrArg f (funext fun i => e _ i.property))]
  exact Affine.integral_state ν D (fun i => projected ν D T G i * f i)

theorem score_reading (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (σ : SpinConfiguration) :
    Affine.meanScore ν D b u γ Finset.univ σ =
      reading (prior ν D) (signal D b) (direction D b u γ) (readPattern (stencil D) σ) := by
  rw [Affine.meanScore_full, reading, Affine.signal_read]
  rfl

theorem score_pair (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (hg : SpinLocal T G) :
    (∫ σ, Affine.meanScore ν D b u γ Finset.univ σ * G σ ∂ν.val.toMeasure) =
      pairing (prior ν D) (signal D b) (direction D b u γ) (projected ν D T G) := by
  simp_rw [score_reading, mul_comm _ (G _)]
  rw [integrated_prior hg D]
  exact Finset.sum_congr rfl fun i _ => congrArg (prior ν D i * ·) (mul_comm _ _)

section Report
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem density_prior (ν : CriticalState) (D : Finset Site) (S : State D → E) (y : E) :
    Mixture.density (prior ν D) S y =
      ∫ σ, Gaussian.kernel (S (readPattern (stencil D) σ)) y ∂ν.val.toMeasure :=
  (Affine.integral_state ν D (fun i => Gaussian.kernel (S i) y)).symm

theorem density_weight (ν : CriticalState) (D : Finset Site) (S : State D → E)
    (hg : SpinLocal T G) (y : E) :
    Mixture.density (prior ν D * projected ν D T G) S y =
      ∫ σ, G σ * Gaussian.kernel (S (readPattern (stencil D) σ)) y ∂ν.val.toMeasure := by
  rw [integrated_prior hg D (fun i => Gaussian.kernel (S i) y)]
  simp only [Mixture.density, Pi.mul_apply, mul_assoc]

theorem posterior_formula (ν : CriticalState) (D : Finset Site) (S : State D → E)
    (hg : SpinLocal T G) (y : E) :
    Mixture.mean (prior ν D) S (projected ν D T G) y =
      (∫ σ, G σ * Gaussian.kernel (S (readPattern (stencil D) σ)) y ∂ν.val.toMeasure) /
        ∫ σ, Gaussian.kernel (S (readPattern (stencil D) σ)) y ∂ν.val.toMeasure := by
  rw [Mixture.mean_eq_div, Pi.div_apply, density_weight ν D S hg, density_prior]

end Report
end StressTensor.Local
end
