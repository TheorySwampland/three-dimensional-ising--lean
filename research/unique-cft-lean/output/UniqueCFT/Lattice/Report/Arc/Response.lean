module

public import UniqueCFT.Lattice.Report.Arc.Spatial
public import UniqueCFT.Lattice.Report.Arc.ResamplingSum

/-! The two families of connected insertions in the exact finite
response. Fine shifts range over the entire lattice, with a
coefficientwise absolutely convergent sum even in finite volume. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} {c : Base B}

namespace Posterior

variable (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y)
    (T : Reading b n Y) (j : ℕ) (x e : Site → Y)

variable [FiniteDimensional ℝ B] (D : Differential A B) (c : Base B)
    (V : Local B Y) (F : Local A Y)

def panelTerm (i : Site) : B :=
  if i ∈ box j then
    connected w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) j x e
      (D.project.toLinearMap.rTensor _ F) (D.fineScore c T i (x i))
  else 0

def fineTerm (i : Site) : B :=
  connected w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) j x e
    (D.project.toLinearMap.rTensor _ F) (shiftA B Y i V)

theorem response_finite (hV : Ratio w a V (D.dot.rTensor _ q)) (l : B →ₗ[ℝ] ℝ) :
    l (D.dot (expect w a q T j x e (fun y => eval y F)) -
      expect w a (D.project.toLinearMap.rTensor _ q) (T.project c D.project) j x e
        (fun y => eval y (D.dot.rTensor _ F))) =
      (∑' i, l (fineTerm w a q T j x e D c V F i)) +
      ∑' i, l (panelTerm w a q T j x e D c F i) := by
  let f := fun y => eval y F
  let J := D.project.toLinearMap.rTensor _ F
  let q₀ := D.project.toLinearMap.rTensor _ q
  let T₀ := T.project c D.project
  have ht := dot_split c D w a q T j x e f
  have hf : D.dot ∘ f = fun y => eval y (D.dot.rTensor _ F) :=
    funext fun y => (Differential.eval_tensor _ _ _).symm
  have hp : D.project ∘ f = fun y => eval y J :=
    funext fun y => (Differential.eval_tensor D.project.toLinearMap _ _).symm
  dsimp only at ht
  rw [hf,hp] at ht
  change l (D.dot (expect w a q T j x e f) - _) = _
  rw [ht,map_add,map_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (energy_sum hV q₀ T₀ j x e (fun y => eval y J) l).tsum_eq.symm
  rw [tsum_eq_sum (s := box j) (fun i hi => by rw [panelTerm,ite_eq_right hi,map_zero])]
  exact Finset.sum_congr rfl fun i hi => by
    rw [panelTerm,ite_eq_left hi,connected_score w a q T j x e D c J hi]

end Posterior

end UniqueCFT.Report.Arc
end
