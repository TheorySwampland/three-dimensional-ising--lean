module

public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Projection.Decompose

/-! A conditional ratio may be represented by a rapidly decreasing
density without fixing a common exponential rate. In the ordered
sum, each changed origin is read exactly once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Projection
open Radial (Weight Space read density past)
open scoped TensorProduct

variable {Y A : Type} [CommRing A] [Algebra ℝ A]

def RapidZero (a : Y) (W : Local A Y) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (x : Site → Y),
    HasSum (fun j => (orderedChange a (coefficient l W).val j ∘ shift (-j)) x) 0

variable [Fintype Y] {w : Weight} {a : Y} {V W : Local A Y} {q : A ⊗[ℝ] Space Y}

def Ratio (w : Weight) (a : Y) (V : Local A Y) (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (x : Site → Y),
    HasSum (fun i => change a (coefficient l V).val i x) (read w x (coefficient l q))

theorem Represents.ratio (h : Represents w a V q) : Ratio w a V q := by
  intro l x
  obtain ⟨_,_,hw,hf,hq⟩ := h l
  rw [← hq,hf.read_bracket hw]
  exact (hf.change_summable a x).hasSum

def OrderedRatio (w : Weight) (a : Y) (V : Local A Y) (q : A ⊗[ℝ] Space Y) : Prop :=
  ∀ (l : A →ₗ[ℝ] ℝ) (x : Site → Y),
    HasSum (fun j => (orderedChange a (coefficient l V).val j ∘ shift (-j)) x)
      (density w a x (coefficient l q))

theorem Ratio.ordered (h : Ratio w a V q) : OrderedRatio w a V q := by
  intro l x
  let f := (coefficient l V).val
  have he := h l (Function.update (past a x) 0 (x 0))
  have hu := h l (Function.update (past a x) 0 a)
  have hz (j) : change a f j (Function.update (past a x) 0 a) = 0 := by
    rw [change,Function.update_idem,sub_self]
  change HasSum (fun i => change a f i _) _ at hu
  simp only [hz] at hu
  rw [density,sub_apply,hu.unique hasSum_zero,sub_zero]
  convert (Equiv.neg Site).hasSum_iff.mpr he using 1
  funext j
  exact (source_change a f x j).symm

theorem OrderedRatio.sub (h : OrderedRatio w a V q) (g : OrderedRatio w a W q) :
    RapidZero a (V-W) := by
  intro l x
  have he := (h l x).sub (g l x)
  rw [sub_self] at he
  exact he.congr fun j => by simp only [map_sub,Submodule.coe_sub,Function.comp_apply,
    orderedChange,Pi.sub_apply,sub_sub_sub_comm]

theorem Ratio.sub (h : Ratio w a V q) (g : Ratio w a W q) :
    RapidZero a (V-W) :=
  h.ordered.sub g.ordered

end UniqueCFT.Report.Arc
end
