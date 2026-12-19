module

public import StressTensor.IsingIII.RealTime.Conservation.Current
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Uniform estimates for the first derivatives of the heated current.
The radial buffer is fixed once, independently of the spatial center.
This permits unrestricted Schwartz functions in integration by parts. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Conservation

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain (energy hasDerivAt_energy)
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    (D : Source h p ha) (M : Unit.Model μ R p)

theorem wick_bound (i j : Fin 3) (v : Point 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : Place,
      ‖lineDeriv ℝ (Divergence.wick D M (-2) 2 i j) (join 0 y) v‖ ≤ C := by
  let w := Divergence.rate 1 • Radial.descendant (tangent h p ha) (Probe.scale h p) 3 v
    (D.W (component i j))
  have hb := Divergence.buffer_bound (tangent h p ha) (Probe.scale h p) 3 1
  have hc := mul_nonneg hb.choose_spec.1 (norm_nonneg w)
  refine ⟨hb.choose * ‖w‖, hc, ?_⟩
  intro y
  have hle : 1 ≤ min (join 0 y 0 - -2) (2 - join 0 y 0) := by norm_num
  rw [(Divergence.wick_slope D M i j (slab_left y) (slab_right y) v).lineDeriv,
    norm_smul, phase_norm, one_mul,
    (Divergence.direction M D i j one_pos hle v).lineDeriv, Divergence.read_apply]
  exact segment_norm M _ _ hc (hb.choose_spec.2 (join 0 y) w) _ _

theorem slice_bound (i j : Fin 3) (v : Point 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ξ η : GNS.space R) (y : Place),
      ‖lineDeriv ℝ (slice D M i j ξ η) (join 0 y) v‖ ≤ ‖ξ‖ * (C * ‖η‖) := by
  obtain ⟨C, hc, hC⟩ := wick_bound D M i j v
  refine ⟨C, hc, ?_⟩
  intro ξ η y
  unfold slice
  rw [(Divergence.matrix_wick_deriv D M i j (slab_left y) (slab_right y) v ξ η).lineDeriv]
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((lineDeriv ℝ (Divergence.wick D M (-2) 2 i j) (join 0 y) v).le_of_opNorm_le (hC y) η)
    (norm_nonneg ξ)

theorem current_bound (i j : Fin 3) (ξ η : GNS.space R) :
    ∃ C : ℝ, ∀ x : Point 2, ‖current D M i j ξ η x‖ ≤ C := by
  refine ⟨∑' p, (D.matrix M i j).envelope ((timeHeat R).T 2 ξ) ((timeHeat R).T 2 η) p, ?_⟩
  intro x
  rw [current_wave]
  exact (D.matrix M i j).wave_bound (smooth_heat (spectrum R) zero_lt_two ξ)
    (smooth_heat (spectrum R) zero_lt_two η) _

theorem derivative_bound (i j : Fin 3) (ξ η : GNS.space R) (k : Fin 3) :
    ∃ C : ℝ, ∀ x : Point 2, ‖lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1)‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := slice_bound D M i j (Pi.single k 1)
  refine ⟨‖ξ‖ * (C * ‖η‖), ?_⟩
  intro x
  have he := hC (backward x ξ) (backward x η) (foot x)
  have hb (z : GNS.space R) : ‖backward x z‖ = ‖z‖ := norm_group _ _ _
  rw [hb, hb] at he
  cases k using Fin.cases with
  | zero =>
    rw [(current_time D M i j ξ η x).lineDeriv, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact he
  | succ k =>
    rw [(current_space D M i j ξ η x k).lineDeriv]
    exact he

theorem current_integrable (i j : Fin 3) (ξ η : GNS.space R) (f : 𝓢(Point 2, ℂ)) :
    Integrable (fun x => f x * current D M i j ξ η x) := by
  obtain ⟨C, hC⟩ := current_bound D M i j ξ η
  exact f.integrable.mul_bdd (current_continuous D M i j ξ η).aestronglyMeasurable
    (Eventually.of_forall hC)

theorem derivative_integrable (i j : Fin 3) (ξ η : GNS.space R)
    (f : 𝓢(Point 2, ℂ)) (k : Fin 3) :
    Integrable (fun x => f x * lineDeriv ℝ (current D M i j ξ η) x (Pi.single k 1)) := by
  obtain ⟨C, hC⟩ := derivative_bound D M i j ξ η k
  exact f.integrable.mul_bdd
    (aestronglyMeasurable_lineDeriv (current_continuous D M i j ξ η) _)
    (Eventually.of_forall hC)

end StressTensor.IsingIII.RealTime.Conservation
end
