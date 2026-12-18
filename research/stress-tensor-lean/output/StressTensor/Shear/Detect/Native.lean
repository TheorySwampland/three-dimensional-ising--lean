module

public import StressTensor.Shear.Detect.Main
public import StressTensor.Shear.Detect.Motion
import Mathlib.Tactic.Linarith

/-!
A native exterior response supplies the rotated shear measurements
before nonvanishing is known.  Testing its half-radius cube against an
exterior pair yields exactly the full-radius spherical profile.  The
same separated Ward experiment now detects both the native response
and the third-level projection of the antipodal difference.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Fusion Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ τ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (P : Native.Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ)

theorem native_linear : Lower.Linear (P.data V).stress := by
  intro x r _
  let T : Tensor →ₗ[ℝ] Ambient μ := {
    toFun := (P.data V).stress x r
    map_add' := by
      intro A B
      simp only [P.stress_image,profile,map_add,Submodule.coe_add,smul_add]
    map_smul' := by
      intro c A
      simp only [P.stress_image,profile,map_smul,Submodule.coe_smul_of_tower,
        RingHom.id_apply,smul_comm (r^3)⁻¹ c] }
  exact ⟨T,fun _ => rfl⟩

theorem native_cross : P.W Lower.cross = P.W Native.face := by
  have he : Lower.cross = (1/2 : ℝ) • (Native.face + Native.face.transpose) := by
    rw [Native.face,Lower.cross,Matrix.transpose_single]
  rw [he,map_smul,map_add,P.W_symmetric,← two_smul ℝ,smul_smul]
  norm_num

theorem native_outer {R : ℝ} (hR : 0 < R) (x : Point 2) (A : Tensor) {X : Ambient μ}
    (hX : X ∈ localSpace μ (outsideAt x R)) :
    ⟪(P.data V).stress x (R/2) A,X⟫ =
      ⟪shiftLp hμ x (profile hcf.1 (P.W A) R),X⟫ := by
  have h₁ : X ∈ KernelScale.space μ {y | R/2 < dist y x} := by
    refine localSpace_mono μ ?_ hX
    intro y hy
    change R/2 < dist y x
    rw [dist_eq_norm]
    linarith only [lt_of_lt_of_le (show R < radius (y-x) from hy) (radius_bound (y-x))]
  have h₂ : shiftLp hμ (-x) X ∈ localSpace μ (outside R) := by
    refine localSpace_mono μ ?_ (shiftLp_local hμ (-x) hX)
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  rw [P.stress_inner V x _ A h₁,← (shiftLp hμ (-x)).inner_map_map,
    shiftLp_add,neg_add_cancel,shiftLp_zero,← predict_inner _ h₂,
    predict_profile hμ hcf (P.W_mode hcf A) (half_pos hR) (half_le_self hR.le),
    ← (shiftLp hμ (-x)).inner_map_map (shiftLp hμ x _) _,shiftLp_add,
    neg_add_cancel,shiftLp_zero]

theorem native_orbit (hm : Lower.Magnetic μ Δ) :
    Lower.ShearOrbit (P.data V).stress (profile hcf.1 (P.W Native.face)) := by
  intro R hR U f g hf hg hf' hg'
  unfold Lower.pairing
  rw [← hm.vector_pair,← hm.vector_pair,
    native_outer hcf P V hR _ _ (hm.vector_local hf hg hf' hg'),
    move_rigid hm P,native_cross hcf P]

theorem native_pair (hm : Lower.Magnetic μ Δ) (hr : Lower.Reads (P.data V).stress) :
    ∃ f g : RealTest, Lower.Exterior 1 f g ∧ ⟪(P.W Native.face).val,hm.vector f g⟫ ≠ 0 := by
  obtain ⟨f,g,he,hn⟩ := Lower.unit_vector hm (native_linear hcf P V)
    (native_orbit hcf P V hm) hr
  rw [profile,one_pow,inv_one,one_smul,Real.log_one,neg_zero,move_zero] at hn
  exact ⟨f,g,he,hn⟩

/-- Joint detection without an assumption of nonzero stress or magnetic
projection, and without a formula for the three-point coefficient. -/
theorem native {hm : Lower.Magnetic μ Δ} (ht : PairTest hm (P.data V) τ)
    (hf : PairFrame hμ hcf.1 (P.data V)) (hr : Lower.Reads (P.data V).stress) :
    P.W Native.face ≠ 0 ∧ Visible hcf.1 (P.data V) := by
  obtain ⟨f,g,he,hn⟩ := native_pair hcf P V hm hr
  refine ⟨?_,visible_of_pair hcf ht hf P.W_sector (P.W_mode hcf Native.face) he hn⟩
  intro hz
  exact hn (by rw [hz,Submodule.coe_zero,inner_zero_left])

end StressTensor.Shear.Detect
