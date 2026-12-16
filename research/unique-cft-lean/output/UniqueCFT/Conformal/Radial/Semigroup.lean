module

public import UniqueCFT.Conformal.Radial.Compression
public import UniqueCFT.Conformal.Radial.Markov
import Mathlib.Tactic.Linarith

/-! The radial semigroup of an actual conformal tangent is selfadjoint.
For positive time its quadratic form is strictly positive, as follows by
repeated halving and strong continuity at zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s t : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

include hμ hcf

theorem S_selfAdjoint (t : ℝ) : IsSelfAdjoint (S hcf.1 t) := by
  obtain ⟨φ,_,hp,hr⟩ := Kelvin.sample hμ hcf
  exact S_selfAdjoint_of_fixed hcf.1 hμ hp hr (fun _ hx => fixed hμ hp hr hx) t

theorem S_symmetric (t : ℝ) (x y : Space μ) :
    ⟪S hcf.1 t x,y⟫ = ⟪x,S hcf.1 t y⟫ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf t)).apply_clm x y

theorem S_project (ht : 0 ≤ t) {x : Ambient μ} (hx : x ∈ localSpace μ (inside 1)) :
    S hcf.1 t ((sphere μ).orthogonalProjectionOnto x) =
      (sphere μ).orthogonalProjectionOnto (move hcf.1 t x) :=
  S_project_of_separation hcf.1 (separation hμ hcf) ht hx

theorem S_add (hu : 0 ≤ s) (ht : 0 ≤ t) :
    S hcf.1 (s+t) = S hcf.1 s * S hcf.1 t :=
  S_add_of_separation hcf.1 (separation hμ hcf) hu ht

theorem S_add_apply (hu : 0 ≤ s) (ht : 0 ≤ t) (x : Space μ) :
    S hcf.1 (s+t) x = S hcf.1 s (S hcf.1 t x) := by
  rw [S_add hμ hcf hu ht]
  rfl

theorem S_inner_sq (ht : 0 ≤ t) (x : Space μ) :
    ⟪S hcf.1 t x,x⟫ = ‖S hcf.1 (t/2) x‖^2 := by
  have hp := div_nonneg ht zero_le_two
  have he := S_add_apply hμ hcf hp hp x
  rw [add_halves] at he
  rw [he,S_symmetric hμ hcf,real_inner_self_eq_norm_sq]

theorem S_kernel (ht : 0 ≤ t) {x : Space μ} (hx : S hcf.1 t x = 0) : x = 0 := by
  have he (n : ℕ) : S hcf.1 (t/2^n) x = 0 := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have h := S_inner_sq hμ hcf (by positivity : 0 ≤ t/2^n) x
      rw [ih,inner_zero_left] at h
      rw [pow_succ,← div_div]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm)
  have hl : Tendsto (fun n : ℕ => t/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have h := ((S_continuous hcf.1 x).tendsto 0).comp hl
  rw [S_zero, one_apply_eq_self] at h
  exact tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds (Eventually.of_forall he)

theorem S_injective (ht : 0 ≤ t) : Function.Injective (S hcf.1 t) := by
  intro x y h
  apply sub_eq_zero.mp
  exact S_kernel hμ hcf ht (by rw [map_sub,h,sub_self])

theorem S_positive (ht : 0 ≤ t) {x : Space μ} (hx : x ≠ 0) :
    0 < ⟪S hcf.1 t x,x⟫ := by
  rw [S_inner_sq hμ hcf ht]
  exact sq_pos_of_pos (norm_pos_iff.mpr (fun h => hx (S_kernel hμ hcf (div_nonneg ht zero_le_two) h)))

end UniqueCFT.Radial
end
