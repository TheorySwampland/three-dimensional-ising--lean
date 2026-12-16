module

public import UniqueCFT.Lattice.Report.Null.LeadingEven
public import UniqueCFT.Lattice.Report.Null.StationaryRead
public import UniqueCFT.Lattice.Report.Null.Parity
public import UniqueCFT.Lattice.Report.Null.Coefficient
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Coefficients of a normalized readout inherit real symmetry
equations. At multiplier one a centered input has zero readout
whenever the corresponding real section must be constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open TensorProduct
open scoped TensorProduct

variable {A E N H : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup N] [Module ℝ N] [AddCommGroup H] [Module ℝ H]
    {B : Base A} {D : Mode ℝ E N H} {P : System B (D.scalar A)}
    (m : Marker P) (hm : ∀ y, m.L ((D.scalar A).U y) = y)
    {S : Module.End ℝ E} {T : Module.End ℝ H} {Z : A ⊗[ℝ] E}

include hm

theorem Marker.coefficient_motion (hs : QuotientSymmetry P (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) (l : A →ₗ[ℝ] ℝ) (Z : A ⊗[ℝ] E) :
    T (coefficient l (m.L Z)) = coefficient l (m.L (S.baseChange A Z)) := by
  have he := m.equivariant_mod hm _ (T.baseChange A) hs.commute hs.preserve
    (fun y => sub_eq_zero.mpr (base_section A hu y) ▸ Submodule.zero_mem _)
  rw [he.1,coefficient_baseChange]

theorem Marker.coefficient_even (hs : QuotientSymmetry P (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) (hz : S.baseChange A Z = Z) (l : A →ₗ[ℝ] ℝ) :
    T (coefficient l (m.L Z)) = coefficient l (m.L Z) := by
  rw [m.coefficient_motion hm hs hu,hz]

theorem Marker.coefficient_odd (hs : QuotientSymmetry P (S.baseChange A))
    (hu : ∀ y, S (D.U y) = D.U (T y)) (hz : S.baseChange A Z = -Z) (l : A →ₗ[ℝ] ℝ) :
    T (coefficient l (m.L Z)) = -coefficient l (m.L Z) := by
  rw [m.coefficient_motion hm hs hu,hz,map_neg,map_neg]

theorem Marker.centered_zero [FiniteDimensional ℝ A] (hd : D.value = 1)
    (ℓ : A ⊗[ℝ] E →ₗ[A] A) (hr : ∀ x, ℓ (P.R x) = ℓ x) (hs : ∀ n, ℓ (P.σ n) = 0)
    (u : E) (hunit : ℓ ((1:A) ⊗ₜ[ℝ] u) = 1) (hz : ℓ Z = 0)
    (hc : ∀ l : A →ₗ[ℝ] ℝ, ∃ c : ℝ, D.U (coefficient l (m.L Z)) = c • u) :
    m.L Z = 0 := by
  let U := D.U.baseChange A
  let b := Module.finBasis ℝ A
  let e := (1:A) ⊗ₜ[ℝ] u
  have he : U (m.L Z) = ℓ (U (m.L Z)) • e := by
    rw [← reassemble b (m.L Z),map_sum,map_sum,Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨c,h⟩ := hc (b.coord i)
    have hu : U (b i ⊗ₜ[ℝ] coefficient (b.coord i) (m.L Z)) = (c • b i) • e := by
      unfold U e
      rw [LinearMap.baseChange_tmul,h,← smul_tmul]
      change (c • b i) ⊗ₜ[ℝ] u = ((c • b i) * 1) ⊗ₜ[ℝ] u
      rw [mul_one]
    rw [hu,map_smul,show ℓ e = 1 from hunit,smul_eq_mul,mul_one]
  have ht : (D.scalar A).value = 1 := by
    change algebraMap ℝ A D.value = 1
    rw [hd,map_one]
  have hv : ℓ (U (m.L Z)) = 0 := (m.stationary_section hm ht ℓ hr hs Z).symm.trans hz
  rw [hv,zero_smul] at he
  exact (hm _).symm.trans ((congrArg m.L he).trans (map_zero m.L))

end UniqueCFT.Report.Null
end
