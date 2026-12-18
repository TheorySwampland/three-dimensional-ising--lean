module

public import StressTensor.Shear.Detect.Triple
public import StressTensor.Native.Frame
public import StressTensor.Shear.Fusion.Action

/-!
The native mirror identity implies the full rigid-motion identity on
magnetic pairs.  Translation is applied after the three reflections
on the insertion, and first on the testing side.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Shear.Detect

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation Fusion
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hm : Lower.Magnetic μ Δ)

theorem vector_translate (c : Point 2) (f g : RealTest) :
    shiftLp hμ c (hm.vector f g) =
      hm.vector (f.compSubConstCLM ℝ c) (g.compSubConstCLM ℝ c) := by
  apply Lp.ext
  exact ((shift_ae hμ c _).trans
    ((shift_preserving hμ c).quasiMeasurePreserving.ae_eq_comp
      (hm.vector_ae f g))).trans (hm.vector_ae _ _).symm

theorem vector_triple (U : Rigid) (u v w : Point 2)
    (h : U.Q = householder w * (householder v * householder u)) (f g : RealTest) :
    reflectLp hμ u (reflectLp hμ v (reflectLp hμ w
        (shiftLp hμ (-U.shift) (hm.vector f g)))) = hm.vector (U.pull f) (U.pull g) := by
  have he (k : RealTest) :
      (mirror u).pull ((mirror v).pull ((mirror w).pull (k.compSubConstCLM ℝ (-U.shift)))) =
        U.pull k := by
    ext x
    simp only [Rigid.pull_apply,SchwartzMap.compSubConstCLM_apply,mirror_motion,
      Matrix.mulVec_mulVec,sub_neg_eq_add]
    rw [U.motion_apply,h]
  rw [vector_translate,vector_reflect,vector_reflect,vector_reflect,he,he]

variable {hμ} {hs : IsScaleCovariant μ Δ} (P : Native.Response hμ hs)

theorem move_mirror (u : Point 2) (A : Tensor) (R : ℝ) (X : Ambient μ) :
    ⟪profile hs (P.W (transform (householder u) A)) R,X⟫ =
      ⟪profile hs (P.W A) R,reflectLp hμ u X⟫ := by
  rw [P.W_mirror,profile,profile,reflect_val,← reflectLp_move,← map_smul,
    ← (reflectLp hμ u).inner_map_map _ X,reflectLp_twice]

theorem move_rigid (U : Rigid) (A : Tensor) (R : ℝ) (f g : RealTest) :
    ⟪shiftLp hμ U.shift (profile hs (P.W (transform U.Q A)) R),hm.vector f g⟫ =
      ⟪profile hs (P.W A) R,hm.vector (U.pull f) (U.pull g)⟫ := by
  obtain ⟨u,v,w,h⟩ := triple U.orthogonal
  rw [← (shiftLp hμ (-U.shift)).inner_map_map (shiftLp hμ U.shift _) _,
    shiftLp_add,neg_add_cancel,shiftLp_zero,h,← TwoPoint.transform_comp,
    ← TwoPoint.transform_comp,move_mirror,move_mirror,move_mirror,vector_triple hμ hm U u v w h]

end StressTensor.Shear.Detect
