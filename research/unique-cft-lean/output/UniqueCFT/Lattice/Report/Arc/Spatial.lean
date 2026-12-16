module

public import UniqueCFT.Lattice.Report.Arc.Insertion
public import UniqueCFT.Lattice.Report.Arc.Derivative
public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse
public import UniqueCFT.Lattice.Report.Arc.CoordinateLimit

/-! Finite and limiting connected pair readings. Each differentiated
panel contributes a covariance of the fine reading against the score
of precisely its observed letter. -/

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

def connected (f g : Local A Y) : A :=
  expect w a q T j x e (fun y => eval y f * eval y g) -
    expect w a q T j x e (fun y => eval y f) * expect w a q T j x e (fun y => eval y g)

theorem connected_score [FiniteDimensional ℝ B] (D : Differential A B) (c : Base B)
    (f : Local B Y) {i : Site} (hi : i ∈ box j) :
    let q₀ := D.project.toLinearMap.rTensor _ q
    let T₀ := T.project c D.project
    pairing w a q₀ T₀ j x e (fun y => eval y f)
      (fun v => reportScore c D a T j x v i) =
      connected w a q₀ T₀ j x e f (D.fineScore c T i (x i)) := by
  intro q₀ T₀
  rw [connected,←pairing_apply w a q₀ T₀ j x e (fun y => eval y f)
    (fun y => eval y (D.fineScore c T i (x i)))]
  refine congrArg _ (funext fun v => ?_)
  rw [D.eval_fineScore,observed_eq a e v hi]
  rfl

def limitPair (R : Module.End A (Local A Y)) (f g : Local A Y) : Local A Y :=
  R (prod A Y f g) - prod A Y (R f) (R g)

variable {w a q T}

theorem Solved.connected_limit [FiniteDimensional ℝ A] (h : Solved w a q T)
    (f g : Local A Y) (x e : Site → Y) :
    RowLimit (fun j => connected w a q T j x e f g)
      (eval x (limitPair (reverse w a q T) f g)) := by
  have hf : RowLimit (fun j => expect w a q T j x e (fun y => eval y f))
      (eval x (reverse w a q T f)) := h.limit f x e
  have hg : RowLimit (fun j => expect w a q T j x e (fun y => eval y g))
      (eval x (reverse w a q T g)) := h.limit g x e
  intro l
  have hp := (h.limit (prod A Y f g) x e l).sub (hf.mul hg l)
  simp only [eval_prod] at hp
  simp only [connected,limitPair,map_sub,eval_prod]
  exact hp

end Posterior

end UniqueCFT.Report.Arc
end
