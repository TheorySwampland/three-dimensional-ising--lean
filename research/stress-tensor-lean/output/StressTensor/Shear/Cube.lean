module

public import StressTensor.Shear.Line
public import StressTensor.Shear.Tilt
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Comparison of cube and round-ball predictions. The cube norm is the
coordinate sup norm on Point 2, while the radial spectrum uses radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial KernelScale QFTInfra.Foundation Submodule
open UniqueCFT (norm_le_euclidean_radius)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {x : Space μ} {F : Ambient μ}

theorem radius_bound (x : Point 2) : radius x ≤ 2 * ‖x‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, ‖x‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      linarith only [sq_nonneg ‖x‖]

theorem ball_inside (hF : F ∈ space μ (Metric.ball (0 : Point 2) r)) :
    F ∈ localSpace μ (inside (2*r)) := by
  refine localSpace_mono μ ?_ hF
  intro x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  exact (radius_bound x).trans_lt (mul_lt_mul_of_pos_left hx zero_lt_two)

def cube (R : ℝ) : Ambient μ →L[ℝ] Ambient μ :=
  (space μ {x : Point 2 | R < ‖x‖}).starProjection

theorem cube_norm_le (R : ℝ) (F : Ambient μ) : ‖cube R F‖ ≤ ‖F‖ :=
  (space μ {x : Point 2 | R < ‖x‖}).norm_starProjection_apply_le _

theorem cube_predict (R : ℝ) (F : Ambient μ) : cube R (predict R F) = cube R F := by
  have h : space μ {x : Point 2 | R < ‖x‖} ≤ space μ (outside R) :=
    localSpace_mono μ (fun x hx => lt_of_lt_of_le hx (norm_le_euclidean_radius x))
  exact DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) F

theorem predict_cube (R : ℝ) (F : Ambient μ) : predict (2*R) (cube R F) = predict (2*R) F := by
  have h : space μ (outside (2*R)) ≤ space μ {x : Point 2 | R < ‖x‖} :=
    localSpace_mono μ (fun x hx => lt_of_mul_lt_mul_left
      (lt_of_lt_of_le hx (radius_bound x)) zero_lt_two.le)
  exact DFunLike.congr_fun (starProjection_comp_starProjection_of_le h) F

include hμ hcf in
theorem predict_reflect (y : Point 2) (hR : 0 < R) (hF : F ∈ localSpace μ (inside R)) :
    predict R (reflectLp hμ y F) = reflectLp hμ y (predict R F) := by
  rw [predict_eq hμ hcf hR (reflectLp_inside hμ y hF),
    predict_eq hμ hcf hR hF,← shell_reflect,reflect_val,reflectLp_move]

theorem profile_inside (x : Space μ) (hr : 0 < r) :
    profile hs x r ∈ localSpace μ (inside r) := by
  have h := move_inside hs (below_inside μ x.property) (-log r)
  rw [neg_neg,Real.exp_log hr,mul_one] at h
  exact Submodule.smul_mem _ _ h

theorem profile_shell (x : Space μ) (r : ℝ) :
    shell hs r (profile hs x r) = (r^3)⁻¹ • x := by
  rw [profile,map_smul,shell_at]

include hμ in
theorem predict_profile (hx : Mode hcf.1 3 x) (hr : 0 < r) (hb : r ≤ R) :
    predict R (profile hcf.1 x r) = profile hcf.1 x R := by
  have hR := hr.trans_le hb
  have ht := sub_nonneg.mpr (Real.log_le_log hr hb)
  have he : (r^3)⁻¹ * (r/R)^3 = (R^3)⁻¹ := by rw [div_pow]; field_simp
  have hf := profile_inside hcf.1 x hr
  rw [predict_eq hμ hcf hR (inside_mono hb hf),shell_grow hμ hcf hr hb hf,profile_shell,
    map_smul,hx _ ht,exponential_cube hr hR,smul_smul,he,Submodule.coe_smul_of_tower,map_smul]
  rfl

/-- The actual predicted image of the leading mode on a cube, allowing
a preliminary reflection to select either diagonal or face shear. -/
def cubeProfile (y : Point 2) (x : Space μ) (R : ℝ) : Ambient μ :=
  cube R (reflectLp hμ y (profile hs x R))

theorem cubeProfile_bound (hx : Mode hcf.1 3 x) (hn : ‖x‖ = 1)
    (y : Point 2) (hR : 0 < R) :
    ((2*R)^3)⁻¹ ≤ ‖cubeProfile hμ hcf.1 y x R‖ ∧
      ‖cubeProfile hμ hcf.1 y x R‖ ≤ (R^3)⁻¹ := by
  have hb : R ≤ 2*R := by linarith
  constructor
  · refine le_trans ?_ (predict_norm_le (2*R) (cubeProfile hμ hcf.1 y x R))
    rw [cubeProfile,predict_cube,predict_reflect hμ hcf _ (hR.trans_le hb)
      (inside_mono hb (profile_inside _ _ hR)),predict_profile hμ hcf hx hR hb,
      LinearIsometry.norm_map,profile_norm hcf.1 _ (hR.trans_le hb),hn,mul_one]
  · refine (cube_norm_le _ _).trans_eq ?_
    rw [LinearIsometry.norm_map,profile_norm hcf.1 _ hR,hn,mul_one]

end StressTensor.Shear
end
