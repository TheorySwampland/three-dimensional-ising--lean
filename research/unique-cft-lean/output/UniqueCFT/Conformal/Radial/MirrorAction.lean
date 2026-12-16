module

public import UniqueCFT.Conformal.Radial.Mirror
public import UniqueCFT.Conformal.Radial.Ball
public import UniqueCFT.Field.Coupling.RigidLaw

/-! The Householder reflection on field samples acts by pullback on
ambient vectors and preserves both completed unit-sphere records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (y : Point 2)
    {r : ℝ} {c : Point 2} {x : Ambient μ}

@[simp] theorem mirror_sample_twice (ω : TemperedField) :
    (mirror y).sample ((mirror y).sample ω) = ω := by
  ext f
  rw [Rigid.sample_apply,Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun z => by simp [Rigid.pull_apply])

@[simp] theorem mirror_sample_zero (ω : TemperedField) : (mirror 0).sample ω = ω := by
  ext f
  rw [Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun z => by simp [Rigid.pull_apply])

theorem mirror_distance (x c : Point 2) :
    radius ((mirror y).motion x - c) = radius (x - (mirror y).motion c) := by
  rw [← mirror_radius y ((mirror y).motion x - c),mirror_sub,mirror_twice]

theorem mirror_local_insideAt (c : Point 2) (r : ℝ) :
    Measurable[localField (insideAt ((mirror y).motion c) r),localField (insideAt c r)]
      (mirror y).sample := by
  have h := (mirror y).sample_local (insideAt c r)
  rwa [show (mirror y).motion ⁻¹' insideAt c r = insideAt ((mirror y).motion c) r by
    ext z; simp [insideAt,mirror_distance]] at h

theorem mirror_local_outsideAt (c : Point 2) (r : ℝ) :
    Measurable[localField (outsideAt ((mirror y).motion c) r),localField (outsideAt c r)]
      (mirror y).sample := by
  have h := (mirror y).sample_local (outsideAt c r)
  rwa [show (mirror y).motion ⁻¹' outsideAt c r = outsideAt ((mirror y).motion c) r by
    ext z; simp [outsideAt,mirror_distance]] at h

def reflectLp : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ ((mirror y).preserving hμ)

theorem reflectLp_ae (x : Ambient μ) :
    reflectLp hμ y x =ᵐ[μ.toMeasure] x ∘ (mirror y).sample :=
  Lp.coeFn_compMeasurePreserving x ((mirror y).preserving hμ)

@[simp] theorem reflectLp_twice (x : Ambient μ) : reflectLp hμ y (reflectLp hμ y x) = x := by
  apply Lp.ext
  refine ((reflectLp_ae hμ y _).trans
    (((mirror y).preserving hμ).quasiMeasurePreserving.ae_eq_comp (reflectLp_ae hμ y x))).trans ?_
  exact Eventually.of_forall fun ω => congrArg x (mirror_sample_twice y ω)

@[simp] theorem reflectLp_origin (x : Ambient μ) : reflectLp hμ 0 x = x := by
  apply Lp.ext
  exact (reflectLp_ae hμ 0 x).trans (Eventually.of_forall fun ω => congrArg x
    (mirror_sample_zero ω))

theorem reflectLp_insideAt (hx : x ∈ localSpace μ (insideAt c r)) :
    reflectLp hμ y x ∈ localSpace μ (insideAt ((mirror y).motion c) r) :=
  pullback_local ((mirror y).preserving hμ) (mirror_local_insideAt y c r) hx

theorem reflectLp_outsideAt (hx : x ∈ localSpace μ (outsideAt c r)) :
    reflectLp hμ y x ∈ localSpace μ (outsideAt ((mirror y).motion c) r) :=
  pullback_local ((mirror y).preserving hμ) (mirror_local_outsideAt y c r) hx

theorem reflectLp_inside (hx : x ∈ localSpace μ (inside r)) :
    reflectLp hμ y x ∈ localSpace μ (inside r) := by
  rw [← insideAt_zero] at hx
  simpa using reflectLp_insideAt hμ y hx

theorem reflectLp_outside (hx : x ∈ localSpace μ (outside r)) :
    reflectLp hμ y x ∈ localSpace μ (outside r) := by
  rw [← outsideAt_zero] at hx
  simpa using reflectLp_outsideAt hμ y hx

def reflect : Space μ →ₗᵢ[ℝ] Space μ where
  toFun x := ⟨reflectLp hμ y x.val,reflectLp_inside hμ y x.property.1,
    reflectLp_outside hμ y x.property.2⟩
  map_add' x z := Subtype.ext (map_add (reflectLp hμ y) x.val z.val)
  map_smul' t x := Subtype.ext (map_smul (reflectLp hμ y) t x.val)
  norm_map' x := (reflectLp hμ y).norm_map x.val

@[simp] theorem reflect_val (x : Space μ) : (reflect hμ y x).val = reflectLp hμ y x.val := rfl

@[simp] theorem reflect_twice (x : Space μ) : reflect hμ y (reflect hμ y x) = x :=
  Subtype.ext (reflectLp_twice hμ y x.val)

@[simp] theorem reflect_origin (x : Space μ) : reflect hμ 0 x = x :=
  Subtype.ext (reflectLp_origin hμ x.val)

end UniqueCFT.Radial
end
