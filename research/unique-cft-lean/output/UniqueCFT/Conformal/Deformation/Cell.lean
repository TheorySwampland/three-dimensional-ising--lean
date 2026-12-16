module

public import UniqueCFT.Conformal.ObservationBoundCellProfile
public import UniqueCFT.Conformal.Probe.Weight
public import UniqueCFT.Conformal.Probe.Interpolation.Basic
public import UniqueCFT.Lattice.Collision.Bound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Physical cell profiles in the probe chart

At fixed chart width the even lattice cell is exactly invariant under
the simultaneous rescaling of position and resolution. The remaining
magnetic normalization is a scalar whose square is the existing dose
factor. The identities include sites outside the finite grid, where
the field is extended by zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation QFTModel.Ising3D Sampling Overlap Contact
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation)
open Lattice.Collision

/-- Conversion from the global Ising field unit to the local unit. -/
def cellScale (ν : CriticalState) (p : NormalizationTest) (Δ r M : ℝ) : ℝ :=
  (normalization ν p M⁻¹)⁻¹ * r ^ Δ * Real.sqrt (axialCorrelation ν ⌊r * M⌋₊)

variable {r M : ℝ} {P : Grid M⁻¹}

theorem cellScale_sq (ν : CriticalState) (p : NormalizationTest) (Δ M : ℝ) (hr : 0 < r) :
    cellScale ν p Δ r M ^ 2 = Spin.doseFactor ν p Δ r M⁻¹ := by
  simpa only [cellScale, mul_pow, sq_abs] using Spin.cellProfile_factor ν p Δ M hr

theorem abs_cellScale (ν : CriticalState) (p : NormalizationTest) (Δ M : ℝ) (hr : 0 < r) :
    |cellScale ν p Δ r M| = Real.sqrt (Spin.doseFactor ν p Δ r M⁻¹) := by
  rw [← cellScale_sq ν p Δ M hr, Real.sqrt_sq_eq_abs]

theorem evenSite_rescale (M : ℝ) (hr : 0 < r) (x : Point 2) :
    evenSite (r * M) (r⁻¹ • x) = evenSite M x := by
  funext i
  simp only [evenSite, Pi.smul_apply, smul_eq_mul]
  rw [show r * M * (r⁻¹ * x i) = M * x i by field_simp]

private theorem one_site (D : Finset Site) (σ : Spin.Pattern D) (j : Site) (c : ℝ) :
    (∑ i : ↥D, Spin.value i σ * (c * if j = i.val then 1 else 0)) =
      c * spinAt D j σ := by
  by_cases hj : j ∈ D
  · rw [Finset.sum_eq_single_of_mem (⟨j, hj⟩ : ↥D) (Finset.mem_univ _), spinAt_mem hj]
    · simp only [ite_true, one_mul, mul_comm c]
      rfl
    · intro i _ hi
      have hn : j ≠ i.val := fun he => hi (Subtype.ext he.symm)
      simp [hn]
  · have hn (i : ↥D) : j ≠ i.val := fun he => hj (he.symm ▸ i.property)
    simp [spinAt, hj, hn]

/-- Contraction over the finite spin coordinates in an arbitrary chart. -/
theorem cellProfile_sum (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (hr : 0 < r) (hP : P.site = evenSite M) (D : Finset Site)
    (A : Point 2 → ℝ) (F : Point 2 → Point 2) (σ : Spin.Pattern D) (x : Point 2) :
    (∑ i : ↥D, Spin.value i σ * Spin.cellProfile ν p Δ r P A F i.val x) =
      (cellScale ν p Δ r M * A x) * field ν D (r * M) σ (r⁻¹ • F x) := by
  simp only [Spin.cellProfile, hP, one_site, cellScale, field, unit, evenSite_rescale M hr]
  have hn := Real.sqrt_pos.mpr (axial_pos ν (r * M))
  generalize Real.sqrt (axialCorrelation ν ⌊r * M⌋₊) = z at hn ⊢
  field_simp

theorem cellProfile_zero (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (hr : 0 < r) (hP : P.site = evenSite M) (D : Finset Site)
    (A : Point 2 → ℝ) (f g : Point 2 → Point 2) (x₀ : Point 2)
    (σ : Spin.Pattern D) (x : Point 2) :
    (∑ i : ↥D, Spin.value i σ * Spin.cellProfile ν p Δ r P A
      (fun y => f (x₀ + r • y)) i.val x) =
      Probe.profile (field ν D (r * M))
        (Probe.line (scaledMap r x₀ 0 f) (scaledMap r x₀ 0 g))
        (fun y => cellScale ν p Δ r M * A y) 0 σ x := by
  rw [cellProfile_sum ν p Δ hr hP, Probe.profile, Probe.line_zero, scaledMap, sub_zero]

theorem cellProfile_one (ν : CriticalState) (p : NormalizationTest) (Δ : ℝ)
    (hr : 0 < r) (hP : P.site = evenSite M) (D : Finset Site)
    (A : Point 2 → ℝ) (f g : Point 2 → Point 2) (x₀ : Point 2)
    (σ : Spin.Pattern D) (x : Point 2) :
    (∑ i : ↥D, Spin.value i σ * Spin.cellProfile ν p Δ r P A
      (fun y => g (x₀ + r • y)) i.val x) =
      Probe.profile (field ν D (r * M))
        (Probe.line (scaledMap r x₀ 0 f) (scaledMap r x₀ 0 g))
        (fun y => cellScale ν p Δ r M * A y) 1 σ x := by
  rw [cellProfile_sum ν p Δ hr hP, Probe.profile, Probe.line_one, scaledMap, sub_zero]

end UniqueCFT.Observation.Deformation
end
