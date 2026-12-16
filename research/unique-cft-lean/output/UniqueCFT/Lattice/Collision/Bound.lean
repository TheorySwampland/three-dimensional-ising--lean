module

public import UniqueCFT.Lattice.Collision.Experiment

/-!
# The collision estimates for finite Ising observations

Both bounds apply to the same zero-extended even-grid field. The moment
bound holds for every order simultaneously. The derivative bound needs
a finite number of dyadic levels once the separation is fixed. In
particular the mesh threshold and all constants are independent of
the number of labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap

universe u
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} {ν : CriticalState} {P C L l R T ε H : ℝ} {N n : ℕ}
    {a : ↥D → B} {b : ↥I → B} {μ : Measure (Point 2)}
    {v : Point 2 → ℝ}

/-- The physical derivative terms in coordinate `i`. -/
def evenTerms (ν : CriticalState) (R : ℝ) (a : ↥D → B) (v : Point 2 → ℝ)
    (i : Fin 3) (n : ℕ) : Terms B (Point 2) n :=
  (Signals.of_shift (field ν D R) (2 / R) ((2 / R) • Pi.single i 1)
    (pairKernel ν D R i)).terms (exteriorPrior a) v n

theorem evenTerms_eq (ν : CriticalState) (hR : 0 < R) (a : ↥D → B) (v : Point 2 → ℝ)
    (i : Fin 3) (n : ℕ) :
    evenTerms ν R a v i n =
      (signals ν D R (evenSite R) (displacement i)).terms (exteriorPrior a) v n := by
  rw [even_shift ν D hR]
  rfl

namespace Parameter

variable (p : Parameter.{u} ν P C L)

/-- Base of the exponential factor in the derivative estimate. Its
definition does not involve the physical width. -/
def derivativeConstant : ℝ :=
  (Regime.mk p.γ 1 p.upper one_pos le_rfl).constant p.base

omit [InnerProductSpace ℝ B] in
theorem mesh (hl : 0 < l) (hδ : l ≤ p.δ)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hf : Buffer a (evenSite R) v l R P) :
    Mesh a (evenSite R) v (p.geometry hl hδ) p.transfer.b N R P p.J := by
  exact ⟨p.ratios, even_sampling (pos_of_mul_pos_right
    ((zero_lt_one.trans_le p.ratios.one_le).trans_le hR)
    ((p.geometry hl hδ).s.width_pos _).le), hf, hR⟩

theorem conditional [MeasurableSpace B] (hl : 0 < l) (hδ : l ≤ p.δ)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hf : Buffer a (evenSite R) v l R P) (hv : Velocity v H)
    (i : Fin 3) (n : ℕ) (ε : ℝ) :
    (evenTerms ν R a v i n).Conditional (p.geometry hl hδ) ε (exteriorPrior a)
      (field ν D R) H p.localConstant N := by
  have hm := p.mesh hl hδ hR hf
  rw [evenTerms_eq ν hm.pos]
  intro roles branch m order y hy
  exact hm.conditional (n := n) (ε := ε) p.transfer p.calibration (displacement_le i) hv order y hy

end Parameter

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B] [IsFiniteMeasure μ]

omit [FiniteDimensional ℝ B] in
theorem regular {ρ : Measure B} [IsProbabilityMeasure ρ]
    (hR : 0 < R) (hv : Velocity v H) (i : Fin 3) (n : ℕ) :
    (evenTerms ν R a v i n).Regular ρ μ := by
  rw [evenTerms_eq ν hR]
  exact even_regular ν R i n hv

namespace Experiment

variable (p : Parameter.{u} ν P C L) (hl : 0 < l) (hδ : l ≤ p.δ)
    (h : Experiment ν C L l R T a b μ)
include hl hδ h

/-- Weighted-kernel bound at unit observable in the full target domain. -/
theorem moment_bound (hR : 1 ≤ l * R) (hT : 1 ≤ l * T) (n : ℕ) :
    Real.sqrt (∫ z, ∫ x, weightedMoment (exteriorPrior a z) (fun _ => 1)
      (field ν D R) x ^ 2 ∂locations μ n ∂inputLaw b) ≤
      labelConstant p.K p.c ^ n * Real.sqrt (n.factorial : ℝ) * l ^ (kappa p.γ * n) :=
  Observation.Collision.moment_bound (measurable_exteriorPrior a)
    (exteriorPrior_nonneg a) (exteriorPrior_sum a)
    p.dose_pos p.moment (h.full_window p hl hδ hR hT) n

/-- Scalar collision estimate after a genuine exterior Gaussian report.
The model and input arrays may be at different resolutions. -/
theorem derivative_bound (hcov : (p.geometry hl hδ).s.Covers ε N)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hT : 1 ≤ (p.geometry hl hδ).s.width N * T)
    (hf : Buffer a (evenSite R) v l R P) (hv : Velocity v H) (i : Fin 3) (n : ℕ) :
    lpNorm ((evenTerms ν R a v i n).derivative ε) 2
      ((inputLaw b).prod (locations μ n)) ≤
      H * p.derivativeConstant ^ n * Real.sqrt (n.factorial : ℝ) * l ^ (kappa p.γ * n - 1) := by
  have hm := p.mesh hl hδ hR hf
  have hw := h.dyadic_windows p hl hδ (p.ratios.one_le.trans hR) hT
  have hvol := volume_bound_of_diameter (s := (p.geometry hl hδ).s) h.volume_le h.diameter
  rw [evenTerms_eq ν hm.pos]
  exact (hm.channels p.transfer p.calibration (displacement_le i)).bound hv
    (even_regular ν R i n hv) hcov (signals_skew _ _ _ _ _) (measurable_exteriorPrior a)
    (exteriorPrior_nonneg a) (exteriorPrior_sum a) p.dose_pos p.moment
    p.one_le_base p.label_le p.volume_le hw hvol

end Experiment
end UniqueCFT.Lattice.Collision
end
