module

public import UniqueCFT.Conformal.Radial.MirrorAction
public import UniqueCFT.Conformal.Radial.Insertion

/-! Covariance of the similarity action, and of the compressed
insertion, under a change of frame by a Householder reflection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (y : Point 2)

theorem mirror_shift (v : Point 2) (ω : TemperedField) :
    shift v ((mirror y).sample ω) = (mirror y).sample (shift ((mirror y).motion v) ω) := by
  ext f
  rw [shift_apply,Rigid.sample_apply,Rigid.sample_apply,shift_apply]
  apply congrArg ω
  ext x
  simp only [Rigid.pull_apply,SchwartzMap.compSubConstCLM_apply,mirror_sub,mirror_twice]

theorem mirror_scale (Δ t : ℝ) (ω : TemperedField) :
    sample Δ t ((mirror y).sample ω) = (mirror y).sample (sample Δ t ω) := by
  ext f
  rw [sample_apply,Rigid.sample_apply,Rigid.sample_apply,sample_apply]
  exact congrArg ω (SchwartzMap.ext fun x => by
    simp only [Diamond.scaleTest_apply,Rigid.pull_apply,mirror_smul])

theorem reflectLp_move (t : ℝ) (x : Ambient μ) :
    reflectLp hμ y (move hs t x) = move hs t (reflectLp hμ y x) := by
  apply Lp.ext
  refine ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp (move_ae hs t x))).trans ?_
  refine EventuallyEq.trans ?_ ((move_ae hs t _).trans
    ((sample_preserving hs t).quasiMeasurePreserving.ae_eq_comp (reflectLp_ae hμ y x))).symm
  exact Eventually.of_forall fun ω => congrArg x (mirror_scale y Δ t ω)

theorem reflectLp_shift (v : Point 2) (x : Ambient μ) :
    reflectLp hμ y (shiftLp hμ v x) =
      shiftLp hμ ((mirror y).motion v) (reflectLp hμ y x) := by
  apply Lp.ext
  refine ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp (shift_ae hμ v x))).trans ?_
  refine EventuallyEq.trans ?_ ((shift_ae hμ _ _).trans
    ((shift_preserving hμ _).quasiMeasurePreserving.ae_eq_comp (reflectLp_ae hμ y x))).symm
  exact Eventually.of_forall fun ω => congrArg x (mirror_shift y v ω)

theorem reflectLp_place (c : Point 2) (r : ℝ) (x : Ambient μ) :
    reflectLp hμ y (place hμ hs c r x) =
      place hμ hs ((mirror y).motion c) r (reflectLp hμ y x) := by
  rw [place_apply,reflectLp_shift,reflectLp_move,place_apply]

theorem reflect_S (t : ℝ) (x : Space μ) :
    reflect hμ y (S hs t x) = S hs t (reflect hμ y x) := by
  apply ext_inner_right ℝ
  intro z
  rw [← (reflect hμ y).inner_map_map _ z,reflect_twice,S_inner,S_inner,reflect_val,reflect_val,
    ← reflectLp_move,← (reflectLp hμ y).inner_map_map _ (reflectLp hμ y z.val),reflectLp_twice]

theorem reflect_transmit (c : Point 2) (r : ℝ) (x : Space μ) :
    reflect hμ y (transmit hμ hs c r x) =
      transmit hμ hs ((mirror y).motion c) r (reflect hμ y x) := by
  apply ext_inner_right ℝ
  intro z
  rw [← (reflect hμ y).inner_map_map _ z,reflect_twice,transmit_inner,transmit_inner,
    reflect_val,reflect_val,← reflectLp_place,
    ← (reflectLp hμ y).inner_map_map _ (reflectLp hμ y z.val),reflectLp_twice]

theorem reflect_fieldAt (d : ℝ) (x : Space μ) (c : Point 2) :
    reflect hμ y (fieldAt hμ hs d x c) =
      fieldAt hμ hs d (reflect hμ y x) ((mirror y).motion c) := by
  rw [fieldAt,map_smul,reflect_transmit,fieldAt,mirror_radius]

end UniqueCFT.Radial
end
