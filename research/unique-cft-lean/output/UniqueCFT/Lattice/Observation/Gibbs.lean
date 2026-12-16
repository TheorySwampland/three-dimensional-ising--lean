module

public import UniqueCFT.Observation.Signal
public import UniqueCFT.Observation.MixturePosterior
public import NonGaussianQFT.Deletion.DSSInfluence
import IsingI.Magnetic.Cutoff

/-!
Orthogonal Gaussian observations of finite Ising systems. The site map from
observation coordinates to vertices may have repetitions or miss vertices.
Consequently one can observe part of a larger Gibbs sample, and two sensors
at the same site simply add their real fields.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open MeasureTheory ProbabilityTheory Real
open scoped Classical RealInnerProductSpace

variable {V ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Read the spin at each reported vertex. -/
def spin (r : ι → V) (i : ι) (σ : V → Bool) : ℝ := DSS.sgn (σ (r i))

theorem spin_sq (r : ι → V) (i : ι) (σ : V → Bool) : spin r i σ ^ 2 = 1 := by
  rw [sq]
  exact DSS.sgn_sq _

theorem spin_flip (r : ι → V) (i : ι) (σ : V → Bool) :
    spin r i (DSS.flipEquiv σ) = -spin r i σ := DSS.sgn_neg _

variable [Fintype V] (J : V → V → ℝ) (h : V → ℝ)

/-- Finite-volume Gibbs weights with arbitrary initial field. -/
def prior (σ : V → Bool) : ℝ := DSS.mass J h σ / DSS.part J h

theorem prior_pos (σ : V → Bool) : 0 < prior J h σ :=
  div_pos (DSS.mass_pos _ _ _) (DSS.part_pos _ _)

theorem prior_nonneg (σ : V → Bool) : 0 ≤ prior J h σ := (prior_pos J h σ).le

theorem prior_sum [DecidableEq V] : ∑ σ, prior J h σ = 1 := by
  unfold prior
  rw [← Finset.sum_div]
  have he : ∑ σ, DSS.mass J h σ = DSS.part J h := by
    unfold DSS.part
    congr! 2
  rw [he, div_self (DSS.part_pos J h).ne']

theorem prior_flip (σ : V → Bool) : prior J 0 (DSS.flipEquiv σ) = prior J 0 σ := by
  unfold prior
  congr 1
  simpa only [neg_zero, DSS.flipEquiv, Equiv.coe_fn_mk] using DSS.mass_flip J 0 σ

variable [Fintype ι] (r : ι → V) {v : ι → E}

/-- The additive field at a vertex, possibly from several sensors. -/
def field (r : ι → V) (v : ι → E) (y : E) (x : V) : ℝ :=
  ∑ i, if r i = x then ⟪v i, y⟫ else 0

theorem field_spin_sum (v : ι → E) (y : E) (σ : V → Bool) :
    (∑ x, field r v y x * DSS.sgn (σ x)) = ∑ i, spin r i σ * ⟪v i, y⟫ := by
  simp only [field, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, spin, mul_comm]

theorem prior_mul_kernel (hv : Signal.Orthogonal v) (y : E) (σ : V → Bool) :
    prior J h σ * Gaussian.kernel (Signal.linear v (spin r) σ) y =
      DSS.mass J (h + field r v y) σ / (DSS.part J h * exp ((∑ i, ‖v i‖ ^ 2) / 2)) := by
  rw [hv.kernel_linear (spin r) (spin_sq r), prior, DSS.mass_field_add, field_spin_sum,
    div_mul_div_comm]

variable [DecidableEq V]

/-- The exact normalizing factor of this posterior update. -/
theorem density_eq (hv : Signal.Orthogonal v) (y : E) :
    Mixture.density (prior J h) (Signal.linear v (spin r)) y =
      DSS.part J (h + field r v y) / (DSS.part J h * exp ((∑ i, ‖v i‖ ^ 2) / 2)) := by
  simp only [Mixture.density, prior_mul_kernel J h r hv, ← Finset.sum_div]
  unfold DSS.part
  congr! 3

/-- Bayes conditioning adds the single-site field from the observations. -/
theorem posterior_eq (hv : Signal.Orthogonal v) (y : E) :
    Mixture.posterior (prior J h) (Signal.linear v (spin r)) y =
      prior J (h + field r v y) := by
  funext σ
  rw [Mixture.posterior, prior_mul_kernel J h r hv, density_eq J h r hv, prior]
  exact div_div_div_cancel_right₀ (mul_pos (DSS.part_pos J h) (exp_pos _)).ne' _ _

/-- Conditional expectation of any statistic under the shifted Gibbs law. -/
theorem mean_eq (hv : Signal.Orthogonal v) (y : E) (u : (V → Bool) → ℝ) :
    Mixture.mean (prior J h) (Signal.linear v (spin r)) u y =
      DSS.average J (h + field r v y) u := by
  simp only [Mixture.mean, posterior_eq J h r hv, prior, div_mul_eq_mul_div, ← Finset.sum_div]
  unfold DSS.average
  congr! 3

theorem mean_spin_eq (hv : Signal.Orthogonal v) (y : E) (x : V) :
    Mixture.mean (prior J h) (Signal.linear v (spin r)) (fun σ => DSS.sgn (σ x)) y =
      DSS.mean J (h + field r v y) x :=
  mean_eq J h r hv y _

theorem cov_eq (hv : Signal.Orthogonal v) (y : E) (x z : V) :
    Mixture.cov (prior J h) (Signal.linear v (spin r))
      (fun σ => DSS.sgn (σ x)) (fun σ => DSS.sgn (σ z)) y =
      DSS.correlation J (h + field r v y) x z -
        DSS.mean J (h + field r v y) x * DSS.mean J (h + field r v y) z := by
  simp only [Mixture.cov, mean_eq J h r hv]
  rfl

/-- The posterior covariance remains nonnegative at arbitrary initial field. -/
theorem cov_nonneg (hJ : ∀ x z, 0 ≤ J x z) (hv : Signal.Orthogonal v)
    (y : E) (x z : V) :
    0 ≤ Mixture.cov (prior J h) (Signal.linear v (spin r))
      (fun σ => DSS.sgn (σ x)) (fun σ => DSS.sgn (σ z)) y := by
  rw [cov_eq J h r hv]
  exact IsingI.Magnetic.covariance_nonneg hJ _ _ _

/-- Ding–Song–Sun bounds every posterior covariance by a zero-field two-point
function on the same finite graph. This includes unobserved vertices. -/
theorem abs_cov_le (hJ : ∀ x z, 0 ≤ J x z) (hv : Signal.Orthogonal v)
    (y : E) (x z : V) :
    |Mixture.cov (prior J h) (Signal.linear v (spin r))
      (fun σ => DSS.sgn (σ x)) (fun σ => DSS.sgn (σ z)) y| ≤ DSS.correlation J 0 x z := by
  rw [abs_of_nonneg (cov_nonneg J h r hJ hv y x z), cov_eq J h r hv]
  exact DSS.covariance_le_zero_field J hJ _ x z

end UniqueCFT.Observation.Gibbs
end
