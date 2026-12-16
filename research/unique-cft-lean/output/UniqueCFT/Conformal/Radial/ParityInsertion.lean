module

public import UniqueCFT.Conformal.Radial.ParityMotion
public import UniqueCFT.Conformal.Radial.Insertion

/-! A translated insertion commutes with spin reversal. Spatial
inversion changes the sign of its center, keeping the same radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

theorem central_shift (v : Point 2) (ω : TemperedField) :
    shift v (central.sample ω) = central.sample (shift (-v) ω) := by
  ext f
  rw [shift_apply,Rigid.sample_apply,Rigid.sample_apply,shift_apply]
  apply congrArg ω
  ext x
  simp [Rigid.pull_apply,SchwartzMap.compSubConstCLM_apply,sub_eq_add_neg,neg_add_rev,add_comm]

theorem spinLp_shift (v : Point 2) (x : Ambient μ) :
    spinLp hμ (shiftLp hμ v x) = shiftLp hμ v (spinLp hμ x) := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (shift_ae hμ v x))).trans ?_
  refine EventuallyEq.trans ?_ ((shift_ae hμ v _).trans
    ((shift_preserving hμ v).quasiMeasurePreserving.ae_eq_comp (spinLp_ae hμ x))).symm
  exact Eventually.of_forall fun ω => congrArg x (map_neg (shift v) ω)

theorem invertLp_shift (v : Point 2) (x : Ambient μ) :
    invertLp hμ (shiftLp hμ v x) = shiftLp hμ (-v) (invertLp hμ x) := by
  apply Lp.ext
  refine ((invertLp_ae hμ _).trans
    ((central.preserving hμ).quasiMeasurePreserving.ae_eq_comp (shift_ae hμ v x))).trans ?_
  refine EventuallyEq.trans ?_ ((shift_ae hμ (-v) _).trans
    ((shift_preserving hμ (-v)).quasiMeasurePreserving.ae_eq_comp (invertLp_ae hμ x))).symm
  exact Eventually.of_forall fun ω => congrArg x (central_shift v ω)

theorem spinLp_place (v : Point 2) (r : ℝ) (x : Ambient μ) :
    spinLp hμ (place hμ hs v r x) = place hμ hs v r (spinLp hμ x) := by
  rw [place_apply,spinLp_shift,spinLp_move,place_apply]

theorem invertLp_place (v : Point 2) (r : ℝ) (x : Ambient μ) :
    invertLp hμ (place hμ hs v r x) = place hμ hs (-v) r (invertLp hμ x) := by
  rw [place_apply,invertLp_shift,invertLp_move,place_apply]

theorem spin_transmit (v : Point 2) (r : ℝ) (x : Space μ) :
    spin hμ (transmit hμ hs v r x) = transmit hμ hs v r (spin hμ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map _ y,spin_twice,transmit_inner,transmit_inner,
    spin_val,spin_val,← spinLp_place,
    ← (spinLp hμ).inner_map_map _ (spinLp hμ y.val),spinLp_twice]

theorem invert_transmit (v : Point 2) (r : ℝ) (x : Space μ) :
    invert hμ (transmit hμ hs v r x) = transmit hμ hs (-v) r (invert hμ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (invert hμ).inner_map_map _ y,invert_twice,transmit_inner,transmit_inner,
    invert_val,invert_val,← invertLp_place,
    ← (invertLp hμ).inner_map_map _ (invertLp hμ y.val),invertLp_twice]

theorem spin_fieldAt (d : ℝ) (x : Space μ) (v : Point 2) :
    spin hμ (fieldAt hμ hs d x v) = fieldAt hμ hs d (spin hμ x) v := by
  rw [fieldAt,map_smul,spin_transmit,fieldAt]

theorem invert_fieldAt (d : ℝ) (x : Space μ) (v : Point 2) :
    invert hμ (fieldAt hμ hs d x v) = fieldAt hμ hs d (invert hμ x) (-v) := by
  rw [fieldAt,map_smul,invert_transmit,fieldAt,
    show radius (-v) = radius v by simp [radius]]

end UniqueCFT.Radial
end
