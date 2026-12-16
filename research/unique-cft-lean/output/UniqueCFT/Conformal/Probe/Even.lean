module

public import UniqueCFT.Conformal.Probe.Interpolation.Coordinates
public import UniqueCFT.Conformal.Probe.Displacement
public import UniqueCFT.Lattice.Collision.Local
import Mathlib.Tactic.Linarith

/-! The three simultaneous even-grid differences have a single
square-integral budget. No separation parameter appears in the cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Observation.Collision Overlap Probe

universe u
variable {B : Type u} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} {ν : CriticalState} {P C L l R T ε H : ℝ} {N : ℕ}
    {a : ↥D → B} {b : ↥I → B} {V : Set (Point 2)}
    {v : ℝ → Point 2 → Fin 3 → ℝ}

theorem Parameter.label_le_derivative (p : Parameter.{u} ν P C L) :
    labelConstant p.K p.c ≤ p.derivativeConstant := by
  refine p.label_le.trans (le_mul_of_one_le_left (zero_le_one.trans p.one_le_base) ?_)
  have ht := (Regime.mk p.γ 1 p.upper one_pos le_rfl).one_le_totalWeight
  linarith

variable [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    [IsFiniteMeasure (volume.restrict V)]

omit [FiniteDimensional ℝ B] in
theorem Parameter.budget {ρ : Measure B} [IsProbabilityMeasure ρ]
    (p : Parameter.{u} ν P C L) (hl : 0 < l) (hδ : l ≤ p.δ)
    (hcov : (p.geometry hl hδ).s.Covers ε N)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hwin : (p.geometry hl hδ).Windows ρ (exteriorPrior a) (field ν D R) (volume.restrict V)
      p.c p.K N)
    (hd : ∀ᵐ x ∂volume.restrict V, ∀ᵐ y ∂volume.restrict V, ‖y - x‖ ≤ L * l)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Buffer a (evenSite R) (fun x => v t x i) l R P)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, Velocity (fun x => v t x i) H)
    (n : ℕ) :
    Budget ρ ((locations volume n).restrict (region V n ε))
      (2 / R) (axes axis) (rates v) (kernel (exteriorPrior a) (field ν D R) n)
      (derivativeCost (p.geometry hl hδ).s 3 H p.derivativeConstant n) := by
  have hRpos := pos_of_mul_pos_right ((zero_lt_one.trans_le p.ratios.one_le).trans_le hR)
    ((p.geometry hl hδ).s.width_pos _).le
  refine budget_of_components
    (D := H * p.derivativeConstant ^ n * Real.sqrt (n.factorial : ℝ) *
      (p.geometry hl hδ).s.target n)
    (T := fun t i => evenTerms ν R a (fun x => v t x i) i n)
    (fun t _ => kernel_components (k := pairKernel ν D R) t) ?_ ?_
  · intro t ht i
    exact (regular hRpos (hv t ht i) i n).derivative_memLp ε
  · intro t ht i
    exact p.derivative_bound hl hδ hcov hR (hf t ht i) (hv t ht i) hwin
      Measure.restrict_le_self hd i n

theorem Experiment.budget (h : Experiment ν C L l R T a b (volume.restrict V))
    (p : Parameter.{u} ν P C L) (hl : 0 < l) (hδ : l ≤ p.δ)
    (hcov : (p.geometry hl hδ).s.Covers ε N)
    (hR : p.J ≤ (p.geometry hl hδ).s.width N * R)
    (hT : 1 ≤ (p.geometry hl hδ).s.width N * T)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i,
      Buffer a (evenSite R) (fun x => v t x i) l R P)
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i, Velocity (fun x => v t x i) H)
    (n : ℕ) :
    Budget (inputLaw b) ((locations volume n).restrict (region V n ε))
      (2 / R) (axes axis) (rates v) (kernel (exteriorPrior a) (field ν D R) n)
      (derivativeCost (p.geometry hl hδ).s 3 H p.derivativeConstant n) := by
  exact p.budget hl hδ hcov hR (h.dyadic_windows p hl hδ (p.ratios.one_le.trans hR) hT)
    h.diameter hf hv n

end UniqueCFT.Lattice.Collision
end
