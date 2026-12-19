module

public import StressTensor.IsingIII.RadialSpin.Odd.Basic
public import UniqueCFT.Conformal.Radial.Eigen

/-! A continuous reading supported inside the unit ball determines a
single sphere state for all exterior observations. Its energy and
discrete symmetries can be verified directly on those observations. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ)
    {x : Space μ} {f : Ambient μ → ℝ}

/-- A state recording a reading on the exterior of the unit sphere. -/
def Records (x : Space μ) (f : Ambient μ → ℝ) : Prop :=
  ∀ G ∈ localSpace μ (outside 1), ⟪x.val, G⟫ = f G

include hμ hcf in
theorem records_of_local (A : Ambient μ →L[ℝ] ℝ)
    (hl : ∀ G, (∀ F ∈ localSpace μ (inside 1), ⟪F, G⟫ = 0) → A G = 0) :
    ∃ x : Space μ, Records x A := by
  let P := sphere μ
  let R := (InnerProductSpace.toDual ℝ (Ambient μ)).symm A
  refine ⟨P.orthogonalProjectionOnto R, fun G hG => ?_⟩
  change ⟪P.starProjection R, G⟫ = A G
  rw [Submodule.inner_starProjection_left_eq_right,
    show ⟪R, P.starProjection G⟫ = A (P.starProjection G) from InnerProductSpace.toDual_symm_apply]
  have he := hl (G - P.starProjection G) (by
    intro F hF
    rw [inner_sub_right, separation hμ hcf F hF G hG, Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr ((sphere μ).starProjection_apply_mem G), sub_self])
  rw [map_sub] at he
  exact (sub_eq_zero.mp he).symm

theorem Records.sub {y : Space μ} {g : Ambient μ → ℝ} (hx : Records x f) (hy : Records y g) :
    Records (x - y) (fun G => f G - g G) := by
  intro G hG
  rw [Submodule.coe_sub, inner_sub_left, hx G hG, hy G hG]

theorem Records.inner (hx : Records x f) (y : Space μ) : ⟪x, y⟫ = f y.val :=
  hx _ (below_outside μ y.property)

theorem Records.zero (hx : Records x f) (hz : x = 0) {G : Ambient μ}
    (hG : G ∈ localSpace μ (outside 1)) : f G = 0 := by
  rw [← hx _ hG, hz, Submodule.coe_zero, inner_zero_left]

theorem Records.even (hx : Records x f) (hf : ∀ G, f (spinLp hμ G) = f G) :
    UniqueCFT.Radial.Even hμ x := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map (spin hμ x) y, spin_twice, hx.inner, hx.inner, spin_val, hf]

theorem Records.reflected (hx : Records x f) (v : Point 2) (c : ℝ)
    (hf : ∀ G, f (reflectLp hμ v G) = c * f G) : reflect hμ v x = c • x := by
  apply ext_inner_right ℝ
  intro y
  rw [← (reflect hμ v).inner_map_map (reflect hμ v x) y, reflect_twice, real_inner_smul_left x y c,
    hx.inner, hx.inner, reflect_val, hf]

/-- One inward displacement suffices because the radial semigroup is positive. -/
theorem Records.mode (hx : Records x f)
    (hf : ∀ G ∈ localSpace μ (outside 1),
      f (unplace hμ hcf.1 0 (Real.exp (-1)) G) = Real.exp (-1) ^ d * f G) :
    Mode hcf.1 d x := by
  apply mode_of_one hμ hcf
  apply ext_inner_right ℝ
  intro y
  have hy := below_outside μ y.property
  have hm := move_outside hcf.1 hy (-1)
  rw [neg_neg, mul_one] at hm
  have ho : move hcf.1 (-1) y.val ∈ localSpace μ (outside 1) :=
    localSpace_mono μ (show outside (Real.exp 1) ⊆ outside 1 from
      fun _ h => (Real.one_lt_exp_iff.mpr one_pos).trans h) hm
  have hu := hf y.val hy
  rw [unplace_apply, neg_zero, shiftLp_zero, Real.log_exp, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp, neg_one_mul] at hu
  rw [S_inner, move_inner, real_inner_smul_left x y (Real.exp (-d)), hx _ ho, hx.inner, hu]

end StressTensor.IsingIII.RadialSpin.Odd
end
