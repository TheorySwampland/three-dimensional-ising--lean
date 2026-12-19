module

public import StressTensor.IsingIII.OPE.Buffered.Local
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Unprojected magnetic and stress insertions at physical separation r.
The two magnetic shells have radius r/32. The stress shell can be
chosen independently, up to and including the exterior radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (Ambient)
open KernelScale (space)
open Joint

variable {η : FieldLaw} {D : ShellData η} {r t ρ : ℝ}

/-- Magnetic pair normalized using the distance between its two sites. -/
def magneticPair (D : ShellData η) (Δ : ℝ) (x e : Point 2) (r : ℝ) : Ambient η :=
  r ^ (2 * Δ) • D.pairVector x e (r / 2)

def quotient (D : ShellData η) (Δ : ℝ) (x e f : Point 2) (r : ℝ) : Ambient η :=
  (r ^ 3)⁻¹ • (magneticPair D Δ x e r - magneticPair D Δ x f r)

/-- The complete local insertion before taking an exterior conditional mean. -/
def remainder (D : ShellData η) (Δ C t : ℝ) (x e f : Point 2) (r : ℝ) : Ambient η :=
  quotient D Δ x e f r - (-(3 * Δ) / (8 * Real.pi * C)) • D.stress x t (Primary.shear e f)

theorem magneticPair_ae (hc : Coherent D) (Δ : ℝ) (x e : Point 2) (hr : 0 < r) :
    magneticPair D Δ x e r =ᵐ[η.toMeasure] fun ω => r ^ (2 * Δ) *
      (D.magnetic (x + (r / 2) • e) (r / 32) ω * D.magnetic (x - (r / 2) • e) (r / 32) ω) := by
  have he := D.pair_identify (r := r / 2) x e (fun y => (hc y).2.bound _ (by positivity))
  filter_upwards [Lp.coeFn_smul (r ^ (2 * Δ)) (D.pairVector x e (r / 2)), he] with ω hs hb
  rw [magneticPair, hs, Pi.smul_apply, smul_eq_mul, hb, ShellData.pairProduct,
    show r / 2 / 16 = r / 32 by ring]

theorem quotient_ae (D : ShellData η) (Δ : ℝ) (x e f : Point 2) (r : ℝ) :
    quotient D Δ x e f r =ᵐ[η.toMeasure] fun ω =>
      (magneticPair D Δ x e r ω - magneticPair D Δ x f r ω) / r ^ 3 := by
  filter_upwards [Lp.coeFn_sub (magneticPair D Δ x e r) (magneticPair D Δ x f r),
    Lp.coeFn_smul (r ^ 3)⁻¹ (magneticPair D Δ x e r - magneticPair D Δ x f r)] with ω h₁ h₂
  rw [quotient, h₂, Pi.smul_apply, smul_eq_mul, h₁, Pi.sub_apply, inv_mul_eq_div]

theorem remainder_ae (D : ShellData η) (Δ C t : ℝ) (x e f : Point 2) (r : ℝ) :
    remainder D Δ C t x e f r =ᵐ[η.toMeasure] fun ω =>
      quotient D Δ x e f r ω - (-(3 * Δ) / (8 * Real.pi * C)) * D.stress x t (Primary.shear e f) ω := by
  let b := -(3 * Δ) / (8 * Real.pi * C)
  filter_upwards [Lp.coeFn_sub (quotient D Δ x e f r) (b • D.stress x t (Primary.shear e f)),
    Lp.coeFn_smul b (D.stress x t (Primary.shear e f))] with ω h₁ h₂
  exact h₁.trans (congrArg (quotient D Δ x e f r ω - ·) h₂)

theorem pair_capped (hc : Coherent D) (Δ : ℝ) (x e : Point 2) (hr : 0 < r) :
    Capped (μ := η) (magneticPair D Δ x e r) := by
  have h₃₂ : 0 < r / 32 := by positivity
  obtain ⟨A,hA⟩ := (hc (x + (r / 2) • e)).2.bound _ h₃₂
  obtain ⟨B,hB⟩ := (hc (x - (r / 2) • e)).2.bound _ h₃₂
  refine ⟨|r ^ (2 * Δ)| * (A * B), ?_⟩
  filter_upwards [magneticPair_ae hc Δ x e hr, hA, hB] with ω he h₁ h₂
  rw [he, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (abs_nonneg _)
    ((abs_nonneg _).trans h₁)) (abs_nonneg _)

theorem quotient_capped (hc : Coherent D) (Δ : ℝ) (x e f : Point 2) (hr : 0 < r) :
    Capped (μ := η) (quotient D Δ x e f r) := by
  obtain ⟨A,hA⟩ := pair_capped hc Δ x e hr
  obtain ⟨B,hB⟩ := pair_capped hc Δ x f hr
  refine ⟨(A + B) / |r ^ 3|, ?_⟩
  filter_upwards [quotient_ae D Δ x e f r, hA, hB] with ω he h₁ h₂
  rw [he, abs_div]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add h₁ h₂)) (abs_nonneg _)

theorem remainder_capped (hc : Coherent D) (Δ C : ℝ) (x e f : Point 2) (ht : 0 < t) (hr : 0 < r) :
    Capped (μ := η) (remainder D Δ C t x e f r) := by
  obtain ⟨A,hA⟩ := quotient_capped hc Δ x e f hr
  obtain ⟨B,hB⟩ := ((hc x).1 (Primary.shear e f)).bound _ ht
  refine ⟨A + |-(3 * Δ) / (8 * Real.pi * C)| * B, ?_⟩
  filter_upwards [remainder_ae D Δ C t x e f r, hA, hB] with ω he h₁ h₂
  rw [he]
  exact (abs_sub _ _).trans (add_le_add h₁ ((abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))))

theorem stress_project (hc : Coherent D) (x : Point 2) (A : Tensor) (ht : 0 < t) (hle : t ≤ ρ) :
    (space η (exterior x ρ)).starProjection (D.stress x t A) = D.stress x ρ A := by
  rcases hle.eq_or_lt with rfl | hlt
  · apply Submodule.starProjection_eq_self_iff.mpr
    rw [← ((hc x).1 A).project _ _ (half_pos ht) (half_lt_self ht)]
    exact Submodule.starProjection_apply_mem _ _
  exact ((hc x).1 A).project _ _ ht hlt

/-- Rescaling by the full distance divides the half-distance error by eight. -/
theorem project_remainder (hc : Coherent D) (Δ C : ℝ) (x e f : Point 2) (r : ℝ)
    (ht : 0 < t) (hle : t ≤ ρ) :
    (space η (exterior x ρ)).starProjection (remainder D Δ C t x e f r) =
      (8 : ℝ)⁻¹ • shellError D Δ (-(3 * Δ) / (Real.pi * C)) ρ x e f (r / 2) := by
  have h₁ : (8 : ℝ)⁻¹ * ((2 * (r / 2)) ^ (2 * Δ) / (r / 2) ^ 3) =
      (r ^ 3)⁻¹ * r ^ (2 * Δ) := by
    rw [mul_div_cancel₀ r two_ne_zero, div_pow, div_div_eq_mul_div]
    ring
  have h₂ : (8 : ℝ)⁻¹ * (-(3 * Δ) / (Real.pi * C)) = -(3 * Δ) / (8 * Real.pi * C) := by
    rw [inv_mul_eq_div, div_div]
    congr 1
    ring
  rw [remainder, map_sub, map_smul, stress_project hc x _ ht hle, quotient,
    magneticPair, magneticPair, ← smul_sub, map_smul, map_smul, map_sub,
    shellError, smul_sub (8 : ℝ)⁻¹, smul_smul, smul_smul, smul_smul, h₁, h₂]
  rfl

end StressTensor.IsingIII.OPE.Buffered
end
