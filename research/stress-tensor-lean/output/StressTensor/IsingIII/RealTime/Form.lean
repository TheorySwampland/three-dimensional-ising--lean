module

public import StressTensor.IsingIII.RealTime.Gap
public import StressTensor.IsingIII.RealTime.Band.Commute

/-! The positive-time matrix of a stress component in Minkowski
conventions. Equality of the damped vectors suffices for equality of
the matrix elements even for unrelated positive gaps. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot join_shift)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}

abbrev evolution (R : WightmanFamily 2) := GNS.timeGroup R Diamond.time

theorem spectrum (R : WightmanFamily 2) : PositiveSpectrum (evolution R) :=
  positiveSpectrum R Diamond.time time_future

theorem heat_cancel {s t u : ℝ} (hu : 0 < u) (hus : u ≤ s) (hut : u ≤ t)
    {ξ η : GNS.space R} (he : (timeHeat R).T s ξ = (timeHeat R).T t η) :
    (timeHeat R).T (s-u) ξ = (timeHeat R).T (t-u) η := by
  apply Band.heat_injective (spectrum R) hu.le
  change (timeHeat R).T u _ = (timeHeat R).T u _
  rw [← (timeHeat R).add u _ hu.le (sub_nonneg.mpr hus),
    ← (timeHeat R).add u _ hu.le (sub_nonneg.mpr hut), add_sub_cancel, add_sub_cancel, he]

namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p) (y : Place)
    (i j : Fin 3) {s t u v ρ : ℝ}

/-- Equation (3), as an operator between its two *undamped* input spaces. -/
def gap (hs : 0 < s) (ht : 0 < t) : GNS.space R →L[ℂ] GNS.space R :=
  phase i j • D.bare M y (component i j) hs ht

theorem gap_inner (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, D.gap M y i j hs ht η⟫_ℂ =
      phase i j * ⟪ξ, D.bare M y (component i j) hs ht η⟫_ℂ := by
  rw [gap, smul_apply, inner_smul_right]

theorem gap_integral (hs : 0 < s) (ht : 0 < t) (hρ : 0 < ρ) (hle : ρ ≤ min s t)
    (ξ η : GNS.space R) :
    ⟪ξ, D.gap M y i j hs ht η⟫_ℂ = phase i j *
      ∫ ω, conj (M.receiveIso (tangent h p ha) (-s) ξ ω) *
        (D.data.stress (join 0 y) ρ (component i j) ω : ℂ) *
          M.receiveIso (tangent h p ha) t η ω ∂(Probe.law μ p).toMeasure := by
  rw [D.gap_inner, D.bare_integral M y _ hs ht hρ hle]

theorem gap_hermitian (hs : 0 < s) (ht : 0 < t) (ξ η : GNS.space R) :
    ⟪ξ, D.gap M y i j hs ht η⟫_ℂ = conj ⟪η, D.gap M y i j ht hs ξ⟫_ℂ := by
  rw [D.gap_inner, D.gap_inner, D.bare_reflect, map_mul, phase_conj, mul_assoc]

theorem gap_adjoint (hs : 0 < s) (ht : 0 < t) :
    (D.gap M y i j hs ht).adjoint = D.gap M y i j ht hs := by
  apply ContinuousLinearMap.ext
  intro η
  apply ext_inner_left ℂ
  intro ξ
  rw [ContinuousLinearMap.adjoint_inner_right, D.gap_hermitian M y i j ht hs, inner_conj_symm]

theorem gap_shorten (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (hus : u ≤ s) (hvt : v ≤ t) (ξ η : GNS.space R) :
    ⟪ξ, D.gap M y i j hs ht η⟫_ℂ =
      ⟪(timeHeat R).T (s-u) ξ, D.gap M y i j hu hv ((timeHeat R).T (t-v) η)⟫_ℂ := by
  rw [D.gap_inner, D.gap_inner, D.bare_left M y _ hs ht hu hus,
    D.bare_right M y _ hu ht hv hvt]

theorem gap_compatible (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    {ξ η ξ' η' : GNS.space R}
    (hx : (timeHeat R).T s ξ = (timeHeat R).T u ξ')
    (hy : (timeHeat R).T t η = (timeHeat R).T v η') :
    ⟪ξ, D.gap M y i j hs ht η⟫_ℂ = ⟪ξ', D.gap M y i j hu hv η'⟫_ℂ := by
  have hx' := heat_cancel (lt_min hs hu) (min_le_left _ _) (min_le_right _ _) hx
  have hy' := heat_cancel (lt_min ht hv) (min_le_left _ _) (min_le_right _ _) hy
  rw [D.gap_shorten M y i j hs ht (lt_min hs hu) (lt_min ht hv) (min_le_left _ _)
      (min_le_left _ _),
    D.gap_shorten M y i j hu hv (lt_min hs hu) (lt_min ht hv) (min_le_right _ _)
      (min_le_right _ _), hx', hy']

/-- A common positive constant for all nine components and all positions. -/
def cost : ℝ := 1 + D.shell_bound.choose * ∑ i : Fin 3, ∑ j : Fin 3, ‖D.W (component i j)‖

theorem cost_pos : 0 < D.cost := by
  have hb := D.shell_bound.choose_spec.1
  unfold cost
  positivity

theorem gap_bound (hs : 0 < s) (ht : 0 < t) :
    ‖D.gap M y i j hs ht‖ ≤ D.cost * ((min s t)^3)⁻¹ := by
  have hρ := lt_min hs ht
  have hb := D.shell_bound.choose_spec.1
  have hx : ‖D.W (component i j)‖ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖D.W (component i j)‖ :=
    (Finset.single_le_sum (f := fun j => ‖D.W (component i j)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i => ∑ j : Fin 3, ‖D.W (component i j)‖)
          (fun _ _ => by positivity) (Finset.mem_univ i))
  rw [gap, norm_smul, phase_norm, one_mul, bare]
  refine (segment_norm M _ _ (by positivity)
    (D.shell_bound.choose_spec.2 (component i j) (join 0 y) _ hρ) _ _).trans ?_
  rw [mul_comm D.cost]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hx hb.le).trans (le_add_of_nonneg_left zero_le_one))
      (by positivity)

end Source
end StressTensor.IsingIII.RealTime
end
