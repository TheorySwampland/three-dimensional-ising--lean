module

public import UniqueCFT.Conformal.Radial.Dilation
public import UniqueCFT.Field.Coupling.RigidLaw
public import UniqueCFT.Field.Parity

/-! Spin reversal and central spatial inversion act on both completed
sphere records. Central spatial inversion is the rigid motion x ↦ -x. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

def central : Rigid where
  Q := -1
  orthogonal := by simp
  shift := 0

@[simp] theorem central_apply (x : Point 2) : central.motion x = -x := by
  simp [Rigid.motion_apply,central,Matrix.neg_mulVec]

@[simp] theorem central_twice (ω : TemperedField) :
    central.sample (central.sample ω) = ω := by
  ext f
  rw [Rigid.sample_apply,Rigid.sample_apply]
  exact congrArg ω (SchwartzMap.ext fun x => by simp [Rigid.pull_apply])

theorem central_continuous : Continuous central.sample :=
  (ContinuousLinearMap.precomp ℝ central.pull :
    TemperedField →L[ℝ] TemperedField).continuous

include hμ in
theorem neg_preserving : MeasurePreserving (fun ω : TemperedField => -ω)
    μ.toMeasure μ.toMeasure := by
  refine ⟨measurable_neg,?_⟩
  have h := spin_flip_of_scaling_limit hμ
  rw [SpinFlipInvariant,show (fun ω : TemperedField => (-1:ℝ) • ω) = fun ω => -ω from
    funext (fun ω : TemperedField => neg_one_smul ℝ ω)] at h
  exact congrArg ProbabilityMeasure.toMeasure h.symm

theorem neg_local (V : Set (Point 2)) :
    Measurable[localField V, localField V] (fun ω : TemperedField => -ω) :=
  @measurable_localField V TemperedField (localField V) (fun ω => -ω)
    (fun _ hf hv => (measurable_eval hf hv).neg)

theorem central_local_inside (r : ℝ) :
    Measurable[localField (inside r), localField (inside r)] central.sample := by
  have h := central.sample_local (inside r)
  rwa [show central.motion ⁻¹' inside r = inside r by
    ext x; simp [inside,radius]] at h

theorem central_local_outside (r : ℝ) :
    Measurable[localField (outside r), localField (outside r)] central.sample := by
  have h := central.sample_local (outside r)
  rwa [show central.motion ⁻¹' outside r = outside r by
    ext x; simp [outside,radius]] at h

def spinLp : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (neg_preserving hμ)

def invertLp : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (central.preserving hμ)

theorem spinLp_ae (x : Ambient μ) :
    spinLp hμ x =ᵐ[μ.toMeasure] fun ω => x (-ω) :=
  Lp.coeFn_compMeasurePreserving x (neg_preserving hμ)

theorem invertLp_ae (x : Ambient μ) :
    invertLp hμ x =ᵐ[μ.toMeasure] x ∘ central.sample :=
  Lp.coeFn_compMeasurePreserving x (central.preserving hμ)

theorem spinLp_local {V : Set (Point 2)} {x : Ambient μ}
    (hx : x ∈ localSpace μ V) : spinLp hμ x ∈ localSpace μ V :=
  pullback_local (neg_preserving hμ) (neg_local V) hx

theorem invertLp_inside {r : ℝ} {x : Ambient μ}
    (hx : x ∈ localSpace μ (inside r)) : invertLp hμ x ∈ localSpace μ (inside r) :=
  pullback_local (central.preserving hμ) (central_local_inside r) hx

theorem invertLp_outside {r : ℝ} {x : Ambient μ}
    (hx : x ∈ localSpace μ (outside r)) : invertLp hμ x ∈ localSpace μ (outside r) :=
  pullback_local (central.preserving hμ) (central_local_outside r) hx

def spin : Space μ →ₗᵢ[ℝ] Space μ where
  toFun x := ⟨spinLp hμ x.val,spinLp_local hμ x.property.1,spinLp_local hμ x.property.2⟩
  map_add' x y := Subtype.ext (map_add (spinLp hμ) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (spinLp hμ) c x.val)
  norm_map' x := (spinLp hμ).norm_map x.val

def invert : Space μ →ₗᵢ[ℝ] Space μ where
  toFun x := ⟨invertLp hμ x.val,invertLp_inside hμ x.property.1,
    invertLp_outside hμ x.property.2⟩
  map_add' x y := Subtype.ext (map_add (invertLp hμ) x.val y.val)
  map_smul' c x := Subtype.ext (map_smul (invertLp hμ) c x.val)
  norm_map' x := (invertLp hμ).norm_map x.val

@[simp] theorem spin_val (x : Space μ) : (spin hμ x).val = spinLp hμ x.val := rfl

@[simp] theorem invert_val (x : Space μ) : (invert hμ x).val = invertLp hμ x.val := rfl

def Even (x : Space μ) : Prop := spin hμ x = x

def InversionOdd (x : Space μ) : Prop := invert hμ x = -x

end UniqueCFT.Radial
end
