module

public import StressTensor.Shear.Matrix.Pair
public import StressTensor.RadialAnalytic.Packet
public import UniqueCFT.Conformal.Radial.Infinity

/-! A radial mode at an arbitrary center, with its physical power of the
radius. The magnetic and current degrees can be different on one law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x : Point 2} {u : Space μ} {F : Ambient μ}

def insertAt (d : ℝ) (u : Space μ) (x : Point 2) (r : ℝ) : Ambient μ :=
  (r^d)⁻¹ • place hμ hs x r u.val

theorem insert_inside (d : ℝ) (u : Space μ) (x : Point 2) (hr : 0 < r) :
    insertAt hμ hs d u x r ∈ localSpace μ (insideAt x r) :=
  Submodule.smul_mem _ _ (place_inside hμ hs x hr (below_inside μ u.property))

theorem insert_continuous (d : ℝ) (u : Space μ) (r : ℝ) :
    Continuous (fun x => insertAt hμ hs d u x r) :=
  (place_continuous hμ hs r u.val).const_smul ((r^d)⁻¹)

theorem insert_bound (hu : Mode hs d u) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ᵐ ω ∂μ.toMeasure, |insertAt hμ hs d u x r ω| ≤ C :=
  Shear.Element.place_bound hμ hs hu r _

theorem insert_bounded (hu : Mode hs d u) (x : Point 2) (r : ℝ) :
    Bounded (insertAt hμ hs d u x r) := by
  obtain ⟨C, _, hC⟩ := insert_bound hμ hs hu r
  exact ⟨C, hC x⟩

theorem insert_pair (hu : Mode hcf.1 d u) (hr : 0 < r) (hb : r ≤ R)
    (hF : F ∈ localSpace μ (outsideAt x R)) :
    ⟪insertAt hμ hcf.1 d u x r, F⟫ = ⟪insertAt hμ hcf.1 d u x R, F⟫ := by
  have hR := hr.trans_le hb
  have hq := div_pos hr hR
  have ht := neg_nonneg.mpr (Real.log_nonpos hq.le ((div_le_one hR).mpr hb))
  have hh := mode_exterior hμ hcf hu ht (unplace_outside hμ hcf.1 hR hF)
  rw [neg_neg, ← Real.rpow_def_of_pos hq] at hh
  rw [← (place hμ hcf.1 x R).inner_map_map, place_unplace, place_move hμ hcf.1 hR hq,
    mul_div_cancel₀ r hR.ne', ← (place hμ hcf.1 x R).inner_map_map u.val, place_unplace] at hh
  rw [insertAt, insertAt, real_inner_smul_left, real_inner_smul_left, hh, ← mul_assoc,
    Real.div_rpow hr.le hR.le, div_eq_mul_inv, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hr d).ne']

theorem insert_spin (d : ℝ) (u : Space μ) (x : Point 2) (r : ℝ) :
    spinLp hμ (insertAt hμ hs d u x r) = insertAt hμ hs d (spin hμ u) x r := by
  rw [insertAt, insertAt, map_smul, place_apply, place_apply, spinLp_shift, spinLp_move, spin_val]

theorem insert_reflect (d : ℝ) (u : Space μ) (v x : Point 2) (r : ℝ) :
    reflectLp hμ v (insertAt hμ hs d u x r) =
      insertAt hμ hs d (reflect hμ v u) ((mirror v).motion x) r := by
  rw [insertAt, insertAt, map_smul, place_apply, place_apply, reflectLp_shift, reflectLp_move,
    reflect_val]

theorem insert_place (d : ℝ) (u : Space μ) (c x : Point 2) (hR : 0 < R) (hr : 0 < r) :
    place hμ hs c R (insertAt hμ hs d u x r) =
      R^d • insertAt hμ hs d u (c + R • x) (R*r) := by
  rw [insertAt, insertAt, map_smul, place_comp hμ hs hR hr, Real.mul_rpow hR.le hr.le,
    mul_inv, smul_smul, mul_inv_cancel_left₀ (Real.rpow_pos_of_pos hR d).ne']

end StressTensor.IsingIII.RadialSpin.Odd
end
