module

public import StressTensor.Native.Remote

/-! The unit direction and its two measured polarizations. The same
normalization is used on every radius, with a factor two for the
difference of the diagonal components. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ}

open UniqueCFT.Coupling (shiftLp)
open Shear

variable {hμ : IsSubsequentialScalingLimit ν p a μ}
    {hs : IsScaleCovariant μ Δ} (hcf : IsConformalField μ Δ)
    {u : Space μ}

theorem profile_sector (hs : IsScaleCovariant μ Δ) (hu : Sector hμ u) (r : ℝ) :
    LocalSector hμ (profile hs u r) := by
  have h := hu.on_ambient
  unfold profile
  constructor
  · rw [map_smul, spinLp_move, h.even]
  · rw [map_smul, reflectLp_move, h.first, map_neg, smul_neg]
  · rw [map_smul, reflectLp_move, h.second, map_neg, smul_neg]
  · rw [map_smul, reflectLp_move, h.third]
  · rw [map_smul, reflectLp_move, h.swap]

theorem profile_reading (hu : Sector hμ u) (hm : Mode hcf.1 3 u) :
    LocalReading hμ (profile hcf.1 u) := by
  refine ⟨fun _ hr => profile_inside hcf.1 u hr, fun r _ => profile_sector hcf.1 hu r,
    ?_, ‖u‖, ?_⟩
  · intro r R hr hb G hG
    rw [← predict_inner (profile _ u r) hG, predict_profile hμ hcf hm hr hb]
  intro r hr
  rw [profile_norm _ _ hr, div_eq_mul_inv, mul_comm]

theorem profile_smul (hs : IsScaleCovariant μ Δ) (u : Space μ) (r c : ℝ) :
    profile hs (c • u) r = c • profile hs u r := by
  rw [profile, profile, Submodule.coe_smul_of_tower, map_smul, smul_comm]

namespace Response

variable (P : Response hμ hs) (Q : Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ)

theorem localReading : LocalReading hμ (profile hcf.1 (Q.W face)) :=
  profile_reading hcf Q.W_sector (Q.W_mode hcf face)

theorem detected_iff : Q.W face ≠ 0 ↔ ∃ G : Outer μ, Q.eval face G ≠ 0 := by
  rw [Ne, Q.toExteriorForm.W_zero_iff hμ hcf, not_forall]

theorem detected (hn : Q.W face ≠ 0) : Detected (profile hcf.1 (Q.W face)) := by
  obtain ⟨G,hG⟩ := (Q.detected_iff hcf).mp hn
  refine ⟨1,one_pos,G.val,G.property,?_⟩
  rw [profile, one_pow, inv_one, one_smul, Real.log_one, neg_zero, move_zero,
    Q.toExteriorForm.W_outer hμ hcf]
  exact hG

theorem cube_line (hsim : Simple hμ hcf.1) (hn : Q.W face ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ CubeLine (LocalSector hμ) δ ∧ CubeLine (LocalDiagonal hμ) δ :=
  cube_of_reading hμ hcf hsim (Q.localReading hcf) (Q.detected hcf hn)

def unit : Space μ := ‖P.W face‖⁻¹ • P.W face

theorem unit_norm (hn : P.W face ≠ 0) : ‖P.unit‖ = 1 := by
  have hp := norm_pos_iff.mpr hn
  rw [unit, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

theorem unit_direction (hn : Q.W face ≠ 0) : Direction hμ hcf.1 Q.unit := by
  exact ⟨Q.W_sector.smul _, mode_smul (Q.W_mode hcf face) _,
    norm_pos_iff.mp (by rw [Q.unit_norm hn]; exact one_pos)⟩

theorem unit_spec (hn : P.W face ≠ 0) : ‖P.W face‖ • P.unit = P.W face := by
  rw [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn), one_smul]

theorem face_image (hn : P.W face ≠ 0) (r : ℝ) :
    (P.data V).stress 0 r face = ‖P.W face‖ • cubeProfile hμ hs 0 P.unit r := by
  rw [P.stress_zero, cubeProfile_eq, reflect_origin, ← map_smul, ← profile_smul, P.unit_spec hn]

theorem axial_image (hn : P.W face ≠ 0) (r : ℝ) :
    (P.data V).stress 0 r axial =
      (2 * ‖P.W face‖) • cubeProfile hμ hs tilt P.unit r := by
  rw [P.stress_zero, cubeProfile_eq, ← map_smul, ← profile_smul, mul_smul,
    ← map_smul, P.unit_spec hn, ← P.W_axial]

end Response
end StressTensor.Native
end
