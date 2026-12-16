module

public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import UniqueCFT.Analysis.Rigidity.Arc.Derivative
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The real form relevant to a complex arc consists of jets
whose constant term is real. No reality restriction is placed on
any positive-degree coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open scoped Classical

def realForm (n : ℕ) : Subalgebra ℝ (Jet ℂ n) where
  carrier := {x | (Jet.constant ℂ n x).im = 0}
  mul_mem' := by
    intro x y hx hy
    change (Jet.constant ℂ n x).im = 0 at hx
    change (Jet.constant ℂ n y).im = 0 at hy
    change (Jet.constant ℂ n (x*y)).im = 0
    rw [map_mul,Complex.mul_im,hx,hy,mul_zero,zero_mul,add_zero]
  add_mem' := by
    intro x y hx hy
    change (Jet.constant ℂ n x).im = 0 at hx
    change (Jet.constant ℂ n y).im = 0 at hy
    change (Jet.constant ℂ n (x+y)).im = 0
    rw [map_add,Complex.add_im,hx,hy,add_zero]
  algebraMap_mem' := by
    intro r
    change (Jet.constant ℂ n (algebraMap ℝ (Jet ℂ n) r)).im = 0
    rw [IsScalarTower.algebraMap_apply ℝ ℂ,(Jet.constant ℂ n).commutes]
    rfl

abbrev RealJet (n : ℕ) := ↥(realForm n)

namespace RealJet

variable {n : ℕ}

theorem real (x : RealJet n) : (Jet.constant ℂ n x.val).im = 0 := x.property

def residue (n : ℕ) : RealJet n →ₐ[ℝ] ℝ where
  toFun x := (Jet.constant ℂ n x.val).re
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intros; simp
  map_mul' x y := by simp [Complex.mul_re,real]
  commutes' r := by
    change (Jet.constant ℂ n (algebraMap ℝ (Jet ℂ n) r)).re = r
    rw [IsScalarTower.algebraMap_apply ℝ ℂ,(Jet.constant ℂ n).commutes]
    rfl

theorem constant_val (x : RealJet n) :
    Jet.constant ℂ n x.val = ((residue n x : ℝ) : ℂ) := by
  apply Complex.ext
  · rfl
  exact real x

theorem residue_zero {x : RealJet n} :
    residue n x = 0 ↔ Jet.constant ℂ n x.val = 0 := by
  rw [constant_val,Complex.ofReal_eq_zero]

theorem residue_nil (n : ℕ) : (RingHom.ker (residue n).toRingHom)^(n+1) = ⊥ := by
  let g := (realForm n).val
  let I := RingHom.ker (Jet.constant ℂ n).toRingHom
  have he : RingHom.ker (residue n).toRingHom = I.comap g := by
    ext x
    exact residue_zero
  rw [he]
  apply le_bot_iff.mp
  refine le_trans (Ideal.le_comap_pow g (K := I) (n+1)) ?_
  rw [show I^(n+1) = ⊥ from Jet.constant_nil ℂ n]
  exact fun x hx => Subtype.ext (show x.val = 0 from hx)

def project (n : ℕ) : RealJet (n+1) →ₐ[ℝ] RealJet n :=
  (((Jet.project n).restrictScalars ℝ).comp (realForm (n+1)).val).codRestrict
    (realForm n) fun x => by
      change (Jet.constant ℂ n (Jet.project n x.val)).im = 0
      rw [Jet.project,Jet.constant_truncate,real]

@[simp] theorem project_val (x : RealJet (n+1)) :
    (project n x).val = Jet.project n x.val := rfl

@[simp] theorem residue_project (x : RealJet (n+1)) :
    residue n (project n x) = residue (n+1) x := by
  change (Jet.constant ℂ n (Jet.project n x.val)).re = _
  rw [Jet.project,Jet.constant_truncate]
  rfl

theorem project_surjective (n : ℕ) : Function.Surjective (project n) := by
  intro x
  obtain ⟨y,hy⟩ := Jet.project_surjective n x.val
  have he : y ∈ realForm (n+1) := by
    change (Jet.constant ℂ (n+1) y).im = 0
    rw [←Jet.constant_truncate (Nat.le_succ n)]
    change (Jet.constant ℂ n (Jet.project n y)).im = 0
    rw [hy,real]
  exact ⟨⟨y,he⟩,Subtype.ext hy⟩

theorem project_killed {x y : RealJet (n+1)} (hx : residue (n+1) x = 0)
    (hy : project n y = 0) : x*y = 0 :=
  Subtype.ext (Jet.project_killed (residue_zero.mp hx)
    (show Jet.project n y.val = 0 from congrArg Subtype.val hy))

def dot (n : ℕ) : RealJet (n+1) →ₗ[ℝ] Jet ℂ n :=
  ((Jet.dot n).restrictScalars ℝ).comp (realForm (n+1)).val.toLinearMap

theorem dot_mul (x y : RealJet (n+1)) :
    dot n (x*y) = dot n x * (project n y).val + (project n x).val * dot n y :=
  Jet.dot_mul x.val y.val

theorem separate {x : RealJet (n+1)} (hc : residue (n+1) x = 0) (hd : dot n x = 0) :
    x = 0 := Subtype.ext (Jet.constant_dot (residue_zero.mp hc) hd)

theorem zero_order (x : RealJet 0) :
    algebraMap ℝ (RealJet 0) (residue 0 x) = x := by
  apply Subtype.ext
  change algebraMap ℝ (Jet ℂ 0) (residue 0 x) = x.val
  rw [IsScalarTower.algebraMap_apply ℝ ℂ]
  exact (congrArg (algebraMap ℂ (Jet ℂ 0)) (constant_val x).symm).trans (Jet.zero_order _)

end RealJet
end UniqueCFT.Rigidity.Arc
end
