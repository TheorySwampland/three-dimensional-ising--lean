module

public import UniqueCFT.Lattice.Strip.Window.Interior.Reality

/-! Passage between an algebra of real operators and a von Neumann
algebra on its complexification. Both directions are formulated on the
generators, before taking the bicommutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior.RealForm

open Entropy.PulseWord.Algebra ContinuousLinearMap
open scoped RealInnerProductSpace ComplexConjugate

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace E] [CompleteSpace H]
    (F : RealForm E H) {A B : VonNeumannAlgebra H}
    {L R : StarSubalgebra ℝ (E →L[ℝ] E)}
    {T : H →L[ℂ] H} {a : E →L[ℝ] E}

def Extends (T : H →L[ℂ] H) (a : E →L[ℝ] E) : Prop :=
  ∀ v, T (F.lift v) = F.lift (a v)

theorem extends_star (h : F.Extends T a) : F.Extends (star T) (star a) := by
  intro v
  have hi (w : E) :
      inner ℂ (F.lift w) (star T (F.lift v)) =
      inner ℂ (F.lift w) (F.lift (star a v)) := by
    rw [star_eq_adjoint, star_eq_adjoint, adjoint_inner_right, h, F.pairing, F.pairing,
      adjoint_inner_right]
  apply ext_inner_left ℂ
  intro z
  obtain ⟨w,u,rfl⟩ := F.total z
  rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hi, hi]

def restriction (A : VonNeumannAlgebra H) : StarSubalgebra ℝ (E →L[ℝ] E) where
  carrier := {a | ∃ T ∈ A, F.Extends T a}
  add_mem' := by
    rintro _ _ ⟨T,hT,e⟩ ⟨U,hU,f⟩
    refine ⟨_,add_mem hT hU,fun v => ?_⟩
    rw [add_apply, add_apply, e, f, map_add]
  mul_mem' := by
    rintro _ _ ⟨T,hT,e⟩ ⟨U,hU,f⟩
    refine ⟨_,mul_mem hT hU,fun v => ?_⟩
    change T (U (F.lift v)) = F.lift _
    rw [f, e]
    rfl
  star_mem' := by
    rintro _ ⟨T,hT,e⟩
    exact ⟨_,star_mem hT,F.extends_star e⟩
  algebraMap_mem' r := by
    refine ⟨_,A.toStarSubalgebra.smul_mem (one_mem _) (r : ℂ),fun v => ?_⟩
    rw [Algebra.algebraMap_eq_smul_one]
    change (r : ℂ) • F.lift v = F.lift (r • v)
    rw [map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl

theorem commutes (h : Apart A B) (hl : L ≤ F.restriction A) (hr : R ≤ F.restriction B) :
    ∀ x ∈ L, ∀ y ∈ R, Commute x y := by
  intro x hx y hy
  obtain ⟨X,hX,hx'⟩ := hl hx
  obtain ⟨Y,hY,hy'⟩ := hr hy
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp (h hX) Y hY
  apply ContinuousLinearMap.ext
  intro v
  have he : Y (X (F.lift v)) = X (Y (F.lift v)) := DFunLike.congr_fun hc (F.lift v)
  rw [hx', hy', hy', hx'] at he
  exact (F.retract _).symm.trans ((congrArg F.proj he.symm).trans (F.retract _))

def extension (L : StarSubalgebra ℝ (E →L[ℝ] E)) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | ∀ c : ℂ, F.re (c • T) ∈ L}
  add_mem' := by
    intro T U h k c
    rw [smul_add]
    have he : F.re (c • T + c • U) = F.re (c • T) + F.re (c • U) := by
      ext v
      rw [F.re_apply, add_apply, map_add]
      rfl
    rw [he]
    exact add_mem (h c) (k c)
  mul_mem' := by
    intro T U h k c
    rw [← smul_mul_assoc, F.re_mul, smul_smul]
    have hu := k 1
    rw [one_smul] at hu
    exact add_mem (mul_mem (h c) hu) (mul_mem (h _) (k _))
  star_mem' := by
    intro T h c
    rw [show c • star T = star (star c • T) by rw [star_smul,star_star], F.re_star]
    exact star_mem (h _)
  algebraMap_mem' c := by
    intro d
    rw [Algebra.algebraMap_eq_smul_one, smul_smul]
    have he : F.re ((d * c) • (1 : H →L[ℂ] H)) = (d * c).re • (1 : E →L[ℝ] E) := by
      ext v
      exact F.proj_smul_lift (d * c) v
    rw [he]
    exact L.smul_mem (one_mem _) _

theorem mem_extension (h : F.Extends T a) (ha : a ∈ L) : T ∈ F.extension L := by
  intro c
  have he : F.re (c • T) = c.re • a := by
    ext v
    rw [F.re_apply, smul_apply, h, F.proj_smul_lift, smul_apply]
  rw [he]
  exact L.smul_mem ha _

end UniqueCFT.StripWindow.Interior.RealForm
end
