module

public import UniqueCFT.Model.Report.Null.LevelFixed
public import UniqueCFT.Model.Report.Null.AnnulusAction
public import UniqueCFT.Analysis.Rigidity.Arc.Banach

/-! Shell averages of the equivariant two-point kernel belong to
the scalar part of the energy level, coefficient by coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Rigidity Rigidity.Ward Rigidity.Arc _root_.UniqueCFT.Radial
open scoped TensorProduct

set_option synthInstance.maxHeartbeats 120000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 800000

variable {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {R : ℝ} {χ : Profile.Vector → ℝ}

def shell {W : Type} [AddCommGroup W] [Module ℝ W] {H : Submodule ℝ W} [FiniteDimensional ℝ ↥H]
    (χ : Profile.Vector → ℝ) (f : Profile.Vector → A ⊗[ℝ] ↥H) (t : ℝ) : A ⊗[ℝ] ↥H :=
  let _ := inducedGroup (A ⊗[ℝ] ↥H)
  let _ := inducedSpace (A ⊗[ℝ] ↥H)
  annulus χ f t

def shellContinuous {W : Type} [AddCommGroup W] [Module ℝ W] {H : Submodule ℝ W} [FiniteDimensional ℝ ↥H]
    (f : Profile.Vector → A ⊗[ℝ] ↥H) : Prop :=
  let _ := inducedGroup (A ⊗[ℝ] ↥H)
  ContinuousOn f {z | z ≠ 0}

theorem tensor_annulus_action {W : Type} [AddCommGroup W] [Module ℝ W] {H : Submodule ℝ W}
    [FiniteDimensional ℝ ↥H] (f : Profile.Vector → A ⊗[ℝ] ↥H) (hχ : Profile.Cutoff χ R)
    (y : Point 2) (T : Module.End ℝ ↥H)
    (he : ∀ z, χ ((mirror y).motion z) = χ z)
    (ht : ∀ z, z ≠ 0 → T.baseChange A (f z) = f ((mirror y).motion z)) (t : ℝ) :
    shellContinuous f → T.baseChange A (shell χ f t) = shell χ f t := by
  let _ := inducedGroup (A ⊗[ℝ] ↥H)
  let _ := inducedSpace (A ⊗[ℝ] ↥H)
  intro hf
  exact annulus_action hχ hf y ((T.baseChange A).restrictScalars ℝ) he ht t

private theorem tensor_shell_fixed {W : Type} [AddCommGroup W] [Module ℝ W] {H : Submodule ℝ W}
    [FiniteDimensional ℝ ↥H] (f : Profile.Vector → A ⊗[ℝ] ↥H)
    (hχ : Profile.Cutoff χ R) (h₁ : ∀ i z, χ ((mirror (axis i)).motion z) = χ z)
    (h₂ : ∀ i j, i ≠ j → ∀ z, χ ((mirror (axis j-axis i)).motion z) = χ z)
    (T : Module.End ℝ ↥H) (V : Point 2 → Module.End ℝ ↥H)
    (hs : ∀ z, z ≠ 0 → T.baseChange A (f z) = f z)
    (ha : ∀ i z, z ≠ 0 → (V (axis i)).baseChange A (f z) = f ((mirror (axis i)).motion z))
    (he : ∀ i j, i ≠ j → ∀ z, z ≠ 0 → (V (axis j-axis i)).baseChange A (f z) =
      f ((mirror (axis j-axis i)).motion z))
    (P : (A ⊗[ℝ] ↥H) → Prop)
    (hp : ∀ y, T.baseChange A y = y →
      (∀ i, (V (axis i)).baseChange A y = y) →
      (∀ i j, i ≠ j → (V (axis j-axis i)).baseChange A y = y) → P y)
    (t : ℝ) (hf : shellContinuous f) : P (shell χ f t) := by
  refine hp _ ?_ ?_ ?_
  · exact tensor_annulus_action f hχ 0 T (fun z => congrArg χ (mirror_origin z))
      (fun z hz => (hs z hz).trans (congrArg f (mirror_origin z).symm)) t hf
  · exact fun i => tensor_annulus_action f hχ (axis i) (V (axis i)) (h₁ i) (ha i) t hf
  exact fun i j hij => tensor_annulus_action f hχ (axis j-axis i) (V (axis j-axis i))
    (h₂ i j hij) (he i j hij) t hf

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)

theorem level_annulus (f : Profile.Vector → A ⊗[ℝ] ↥(level hcf.1 d))
    (hχ : Profile.Cutoff χ R)
    (h₁ : ∀ i z, χ ((mirror (axis i)).motion z) = χ z)
    (h₂ : ∀ i j, i ≠ j → ∀ z, χ ((mirror (axis j-axis i)).motion z) = χ z)
    (hs : ∀ z, z ≠ 0 → (levelSpin hμ hcf d).baseChange A (f z) = f z)
    (ha : ∀ i z, z ≠ 0 → (levelReflect hμ hcf d (axis i)).baseChange A (f z) =
      f ((mirror (axis i)).motion z))
    (he : ∀ i j, i ≠ j → ∀ z, z ≠ 0 →
      (levelReflect hμ hcf d (axis j-axis i)).baseChange A (f z) =
        f ((mirror (axis j-axis i)).motion z)) (t : ℝ) :
    let _ := finite_level hμ hcf.1 d
    shellContinuous (A := A) (H := level hcf.1 d) f →
    levelInclude hμ hcf A d
      (levelProject hμ hcf A d (shell (A := A) (H := level hcf.1 d) χ f t)) =
      shell (A := A) (H := level hcf.1 d) χ f t := by
  intro hfd hf
  exact tensor_shell_fixed (A := A) (H := level hcf.1 d) f hχ h₁ h₂
    (levelSpin hμ hcf d) (levelReflect hμ hcf d) hs ha he
    (fun y => levelInclude hμ hcf A d (levelProject hμ hcf A d y) = y)
    (levelInclude_fixed hμ hcf A) t hf

end UniqueCFT.Report.Null
end
