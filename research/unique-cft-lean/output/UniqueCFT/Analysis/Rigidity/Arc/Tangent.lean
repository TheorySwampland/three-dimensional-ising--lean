module

public import UniqueCFT.Analysis.Rigidity.Arc.RealForm
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! The derivative of a complex arc with real constant term may
itself have a nonreal constant term. The square-zero component keeps
this information while the residue remains real. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open TrivSqZeroExt
open scoped Classical

abbrev DualJet (n : ℕ) := TrivSqZeroExt (Jet ℂ n) (Jet ℂ n)

instance (n : ℕ) : FiniteDimensional ℝ (DualJet n) :=
  inferInstanceAs (FiniteDimensional ℝ (Jet ℂ n × Jet ℂ n))

def tangentForm (n : ℕ) : Subalgebra ℝ (DualJet n) :=
  (realForm n).comap (fstHom ℝ (Jet ℂ n) (Jet ℂ n))

abbrev TangentJet (n : ℕ) := ↥(tangentForm n)

namespace TangentJet

variable {n : ℕ}

def value (n : ℕ) : TangentJet n →ₐ[ℝ] RealJet n :=
  ((fstHom ℝ (Jet ℂ n) (Jet ℂ n)).comp (tangentForm n).val).codRestrict (realForm n)
    fun x => x.property

def embed (n : ℕ) : RealJet n →ₐ[ℝ] TangentJet n :=
  ((inlAlgHom ℝ (Jet ℂ n) (Jet ℂ n)).comp (realForm n).val).codRestrict (tangentForm n)
    fun x => x.property

def velocity (n : ℕ) : Jet ℂ n →ₗ[ℝ] TangentJet n where
  toFun x := ⟨inr x,show (0 : Jet ℂ n) ∈ realForm n from (realForm n).zero_mem⟩
  map_add' x y := Subtype.ext (inr_add (Jet ℂ n) x y)
  map_smul' r x := Subtype.ext (inr_smul (Jet ℂ n) r x)

@[simp] theorem value_embed (x : RealJet n) : value n (embed n x) = x := rfl

@[simp] theorem value_velocity (x : Jet ℂ n) : value n (velocity n x) = 0 := rfl

theorem embed_injective (n : ℕ) : Function.Injective (embed n) :=
  Function.LeftInverse.injective (value_embed (n := n))

theorem velocity_injective (n : ℕ) : Function.Injective (velocity n) :=
  Function.LeftInverse.injective (g := fun x : TangentJet n => x.val.snd) (fun _ => rfl)

theorem velocity_mul (x : Jet ℂ n) (y : RealJet n) :
    velocity n x * embed n y = velocity n (x * y.val) :=
  Subtype.ext (inr_mul_inl y.val x)

theorem mul_velocity (x : RealJet n) (y : Jet ℂ n) :
    embed n x * velocity n y = velocity n (x.val * y) :=
  Subtype.ext (inl_mul_inr x.val y)

theorem velocity_square (x y : Jet ℂ n) :
    velocity n x * velocity n y = 0 :=
  Subtype.ext (inr_mul_inr (Jet ℂ n) x y)

theorem kernel_mul (x y : TangentJet n) (hx : value n x = 0)
    (hy : value n y = 0) : x*y = 0 := by
  have he (a : TangentJet n) (ha : value n a = 0) :
      a = velocity n a.val.snd := by
    apply Subtype.ext
    apply TrivSqZeroExt.ext
    · exact congrArg Subtype.val ha
    rfl
  rw [he x hx,he y hy,velocity_square]

def residue (n : ℕ) : TangentJet n →ₐ[ℝ] ℝ := (RealJet.residue n).comp (value n)

end TangentJet
end UniqueCFT.Rigidity.Arc
end
