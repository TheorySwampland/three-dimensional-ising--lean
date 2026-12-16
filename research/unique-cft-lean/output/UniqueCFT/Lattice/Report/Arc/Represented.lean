module

public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Arc.Resampling
public import UniqueCFT.Lattice.Report.Null.Resampling.Bracket
public import UniqueCFT.Lattice.Report.Null.Resampling.RegularSpan
public import UniqueCFT.Lattice.Report.Null.Resampling.ShiftEnergy
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Every represented direction satisfies the one-letter energy
identity. For an arc, the identity follows from its physical residue
and its represented derivative when those two maps separate the
coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial Instrument
open Resampling (Consistent RegularEnergy realPart)
open Allowed (evaluation)
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {w : Weight} {a : Y}
    {V : A ⊗[ℝ] ↥(localized Y)} {q : A ⊗[ℝ] Space Y}

theorem Represents.regularEnergy (h : Represents w a V q) : RegularEnergy w a q := by
  intro l
  obtain ⟨r,C,hr,hf,he⟩ := h l
  rw [←he]
  exact Resampling.consistent_bracket hf hr a

theorem Represents.push (h : Represents w a V q) (d : A →ₗ[ℝ] B) :
    Represents w a (d.rTensor _ V) (d.rTensor _ q) := by
  intro l
  simp only [coefficient_apply]
  exact h (l.comp d)

theorem regularEnergy_push (h : RegularEnergy w a q) (d : A →ₗ[ℝ] B) :
    RegularEnergy w a (d.rTensor _ q) := by
  intro l
  rw [coefficient_apply]
  exact h (l.comp d)

omit [Fintype Y] in
private theorem readout {S : Type} [AddCommGroup S] [Module ℝ S] (F : S →ₗ[ℝ] ℝ)
    (q : A ⊗[ℝ] S) (l : A →ₗ[ℝ] ℝ) :
    l (TensorProduct.rid ℝ A (F.lTensor A q)) = F (coefficient l q) := by
  induction q using TensorProduct.inductionOn with
  | tmul c s => simp [mul_comm]
  | add q r hq hr => simp only [map_add,hq,hr]

theorem regularEnergy_of_derivative (b : Base A) (d : A →ₗ[ℝ] B)
    (sep : ∀ t : A, b.residue t = 0 → d t = 0 → t = 0)
    (hr : Consistent w a (realPart b q)) (hd : RegularEnergy w a (d.rTensor _ q)) :
    RegularEnergy w a q := by
  intro l k x z i c
  let F := (score w x (Function.update z i c) (fun _ => a) - score w x z (fun _ => a)) -
    (read w (evaluation i.val (overwrite (box k) x z) c) -
      read w (evaluation i.val (overwrite (box k) x z) (z i)))
  let t := TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q)
  have ht : t = 0 := by
    apply sep
    · change b.residue.toLinearMap (TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q)) = 0
      rw [readout]
      exact sub_eq_zero.mpr (hr x z i c)
    let g := Module.Basis.ofVectorSpace ℝ B
    apply g.ext_elem
    intro r
    have he := hd (g.coord r)
    rw [coefficient_apply] at he
    change (g.coord r).comp d (TensorProduct.rid ℝ A (F.toLinearMap.lTensor A q)) =
      g.coord r 0
    rw [map_zero,readout]
    exact sub_eq_zero.mpr (he x z i c)
  have he : F (coefficient l q) = 0 :=
    (readout F.toLinearMap q l).symm.trans (by change l t = 0; rw [ht,map_zero])
  exact sub_eq_zero.mp he

theorem Represents.regular_arc {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {a : P.menu.A} {q : A ⊗[ℝ] Space P.menu.A} {U : B ⊗[ℝ] ↥(localized P.menu.A)}
    {D : Differential A B} (h : Represents w a U (D.dot.rTensor _ q))
    (b : Base A) (sep : ∀ t : A, b.residue t = 0 → D.dot t = 0 → t = 0)
    (hv : realPart b q ∈ P.states w a) : RegularEnergy w a q :=
  regularEnergy_of_derivative b D.dot sep
    (Resampling.consistent_of_span w a (Submodule.le_topologicalClosure _
      (Submodule.subset_span hv))) h.regularEnergy

end UniqueCFT.Report.Arc
end
