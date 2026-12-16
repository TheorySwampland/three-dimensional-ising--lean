module

public import UniqueCFT.Conformal.Radial.Parity
public import UniqueCFT.Conformal.Radial.Mode

/-! Both parities commute with the ambient dilation and its compression.
In particular each parity can be taken within a single energy space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)

@[simp] theorem central_neg (ω : TemperedField) :
    central.sample (-ω) = -central.sample ω := by
  ext f
  rfl

theorem central_scale (Δ t : ℝ) (ω : TemperedField) :
    central.sample (sample Δ t ω) = sample Δ t (central.sample ω) := by
  ext f
  rw [Rigid.sample_apply,sample_apply,sample_apply,Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun x => by simp [Diamond.scaleTest_apply,Rigid.pull_apply])

@[simp] theorem spinLp_twice (x : Ambient μ) : spinLp hμ (spinLp hμ x) = x := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (spinLp_ae hμ x))).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (neg_neg ω)

@[simp] theorem invertLp_twice (x : Ambient μ) : invertLp hμ (invertLp hμ x) = x := by
  apply Lp.ext
  refine ((invertLp_ae hμ _).trans
    ((central.preserving hμ).quasiMeasurePreserving.ae_eq_comp (invertLp_ae hμ x))).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (central_twice ω)

theorem spinLp_invertLp (x : Ambient μ) :
    spinLp hμ (invertLp hμ x) = invertLp hμ (spinLp hμ x) := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (invertLp_ae hμ x))).trans ?_
  refine EventuallyEq.trans ?_ ((invertLp_ae hμ _).trans
    ((central.preserving hμ).quasiMeasurePreserving.ae_eq_comp (spinLp_ae hμ x))).symm
  exact Eventually.of_forall fun ω => congrArg x (central_neg ω)

theorem spinLp_move (t : ℝ) (x : Ambient μ) :
    spinLp hμ (move hs t x) = move hs t (spinLp hμ x) := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp (move_ae hs t x))).trans ?_
  refine EventuallyEq.trans ?_ ((move_ae hs t _).trans
    ((sample_preserving hs t).quasiMeasurePreserving.ae_eq_comp (spinLp_ae hμ x))).symm
  exact Eventually.of_forall fun ω => congrArg x (map_neg (sample Δ t) ω)

theorem invertLp_move (t : ℝ) (x : Ambient μ) :
    invertLp hμ (move hs t x) = move hs t (invertLp hμ x) := by
  apply Lp.ext
  refine ((invertLp_ae hμ _).trans
    ((central.preserving hμ).quasiMeasurePreserving.ae_eq_comp (move_ae hs t x))).trans ?_
  refine EventuallyEq.trans ?_ ((move_ae hs t _).trans
    ((sample_preserving hs t).quasiMeasurePreserving.ae_eq_comp (invertLp_ae hμ x))).symm
  exact Eventually.of_forall fun ω => congrArg x (central_scale Δ t ω).symm

@[simp] theorem spin_twice (x : Space μ) : spin hμ (spin hμ x) = x :=
  Subtype.ext (spinLp_twice hμ x.val)

@[simp] theorem invert_twice (x : Space μ) : invert hμ (invert hμ x) = x :=
  Subtype.ext (invertLp_twice hμ x.val)

theorem spin_invert (x : Space μ) : spin hμ (invert hμ x) = invert hμ (spin hμ x) :=
  Subtype.ext (spinLp_invertLp hμ x.val)

theorem spin_S (t : ℝ) (x : Space μ) :
    spin hμ (S hs t x) = S hs t (spin hμ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (spin hμ).inner_map_map _ y,spin_twice,S_inner,S_inner,spin_val,spin_val,
    ← spinLp_move,← (spinLp hμ).inner_map_map _ (spinLp hμ y.val),spinLp_twice]

theorem invert_S (t : ℝ) (x : Space μ) :
    invert hμ (S hs t x) = S hs t (invert hμ x) := by
  apply ext_inner_right ℝ
  intro y
  rw [← (invert hμ).inner_map_map _ y,invert_twice,S_inner,S_inner,invert_val,invert_val,
    ← invertLp_move,← (invertLp hμ).inner_map_map _ (invertLp hμ y.val),invertLp_twice]

variable {hs}

theorem Mode.spin_mode {x : Space μ} (hx : Mode hs d x) : Mode hs d (spin hμ x) := by
  intro t ht
  rw [← spin_S,hx t ht,map_smul]

theorem Mode.invert_mode {x : Space μ} (hx : Mode hs d x) : Mode hs d (invert hμ x) := by
  intro t ht
  rw [← invert_S,hx t ht,map_smul]

end UniqueCFT.Radial
end
