module

public import UniqueCFT.Lattice.Report.Spatial.Coordinate
public import UniqueCFT.Lattice.Report.Reversal

/-! Rotating both finite windows preserves each posterior row error,
including the normalization of that individual row. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.Action

open MeasureTheory Mixing QFTModel.Ising3D
open Entropy (Pattern readPattern cylinder)
open scoped Classical

variable {G : Type} [Group G] [Fintype G] {D : Action G} {s t : Finset Site}
    {A : Type} [Fintype A] (ν : CriticalState) (hs : D.Stable s) (ht : D.Stable t) (g : G)

def Stable.sites : Equiv.Perm ↥s where
  toFun i := ⟨(D.motion g).site i.val,(hs g _).mpr i.property⟩
  invFun i := ⟨(D.motion g).site.symm i.val,(hs g _).mp (by rw [Equiv.apply_symm_apply]; exact i.property)⟩
  left_inv _ := Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv _ := Subtype.ext (Equiv.apply_symm_apply _ _)

def Stable.pattern : Equiv.Perm (Pattern s) :=
  Equiv.arrowCongr (hs.sites g).symm (Equiv.refl _)

theorem Stable.pattern_apply (x : Pattern s) (i : ↥s) :
    hs.pattern g x i = x ⟨(D.motion g).site i.val,(hs g _).mpr i.property⟩ := rfl

theorem Stable.indicator (x : Pattern s) (σ : SpinConfiguration) :
    patternInd x (fun i => σ ((D.motion g).site i)) =
      patternInd ((hs.pattern g).symm x) σ := by
  have he : (fun i => σ ((D.motion g).site i)) ∈ cylinder x ↔
      σ ∈ cylinder ((hs.pattern g).symm x) := by
    change hs.pattern g (readPattern s σ) = x ↔ readPattern s σ = (hs.pattern g).symm x
    exact (Equiv.eq_symm_apply _).symm
  simp only [patternInd,Set.indicator_apply,he,Pi.one_apply]

theorem Stable.mass_symm (x : Pattern s) :
    (microscopic ν s).mass ((hs.pattern g).symm x) = (microscopic ν s).mass x := by
  have h := D.spin ν g (patternInd_local x)
  simp only [hs.indicator] at h
  exact (patternInd_mean ν ((hs.pattern g).symm x)).symm.trans (h.trans (patternInd_mean ν x))

theorem Stable.joint_symm (x : Pattern s) (y : Pattern t) :
    ν.val.toMeasure.real (cylinder ((hs.pattern g).symm x) ∩ cylinder ((ht.pattern g).symm y)) =
      ν.val.toMeasure.real (cylinder x ∩ cylinder y) := by
  have hu := ((patternInd_local x).mono (Finset.subset_union_left (s₂ := t))).mul
    ((patternInd_local y).mono Finset.subset_union_right)
  have h := D.spin ν g hu
  simp only [hs.indicator,ht.indicator] at h
  exact (patternInd_joint ν _ _).symm.trans (h.trans (patternInd_joint ν x y))

theorem Stable.kernel_symm (x : Pattern s) (y : Pattern t) :
    kernel ν s t ((hs.pattern g).symm x,(ht.pattern g).symm y) = kernel ν s t (x,y) := by
  simp only [kernel,Entropy.Transfer.pair,hs.mass_symm ν,ht.mass_symm ν]
  exact congrArg (· / _) (hs.joint_symm ν ht g x y)

theorem Stable.mean_symm (f : Pattern s → ℝ) :
    (microscopic ν s).mean (fun x => f ((hs.pattern g).symm x)) =
      (microscopic ν s).mean f := by
  rw [Law.mean,Law.mean]
  refine Fintype.sum_equiv (hs.pattern g).symm _ _ fun x => ?_
  rw [hs.mass_symm ν]

theorem Stable.posterior (T : Pattern s → Law A) (a : A) (f : Pattern s → ℝ) :
    ((microscopic ν s).posterior (T ∘ hs.pattern g) a).mean f =
      ((microscopic ν s).posterior T a).mean (fun x => f ((hs.pattern g).symm x)) := by
  have he : ((microscopic ν s).bind (T ∘ hs.pattern g)).mass a =
      ((microscopic ν s).bind T).mass a := by
    rw [Law.bind_mass,Law.bind_mass,← hs.mean_symm ν g]
    simp only [Function.comp_apply,Equiv.apply_symm_apply]
  apply mul_left_cancel₀ (((microscopic ν s).bind T).positive a).ne'
  rw [Law.posterior_mean,← he,Law.posterior_mean,← hs.mean_symm ν g]
  simp only [Function.comp_apply,Equiv.apply_symm_apply]

include ht in
theorem Stable.loss_eq (T : Pattern s → Law A) (a : A) :
    loss (microscopic ν s) (microscopic ν t) (T ∘ hs.pattern g) (kernel ν s t) a =
      loss (microscopic ν s) (microscopic ν t) T (kernel ν s t) a := by
  rw [loss,loss,← ht.mean_symm ν g]
  simp_rw [hs.posterior ν g,hs.kernel_symm ν ht g]

end UniqueCFT.Report.Spatial.Action
end
