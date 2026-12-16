module

public import UniqueCFT.Lattice.Report.Arc.Output.Relabel
public import UniqueCFT.Lattice.Report.Arc.CenterLaw
public import UniqueCFT.Lattice.Report.Arc.PosteriorUnit

/-! The output odds at the origin give the increment of the
posterior weight of any finite word, at any one of its sites.
Each comparison is evaluated in the same reference table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Output

open QFTModel.Ising3D Null Radial Posterior Instrument
open Resampling (Word)
open Allowed (evaluation)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {b : Null.Base A} {n m : ℕ} {w : Weight} {a : Y} {q u : A ⊗[ℝ] Space Y}
    {T : Reading b n Y} {F : (Site → Y) → A}

def wordWeight (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading b n Y)
    (m : ℕ) (x : Site → Y) (z : Word Y m) :=
  let X := overwrite (box m) x (fun _ => a)
  eval X (reverse w a q T (ratio T m X z))

theorem word_base (hs : Solved w a q T) (m : ℕ) (x : Site → Y) :
    wordWeight w a q T m x (fun _ => a) = 1 := by
  let X := overwrite (box m) x (fun _ => a)
  have ht : (box m).restrict X = fun _ => a :=
    funext fun i => overwrite_val x (fun _ => a) i
  have he : ratio T m X (fun _ => a) = unit A Y := by
    refine eval_ext fun y => ?_
    rw [←ht,ratio_self,eval_unit]
  change eval X (reverse w a q T (ratio T m X (fun _ => a))) = _
  rw [he,hs.reverse_unit,eval_unit]

theorem word_step (hs : Solved w a q T) (x : Site → Y) (z : Word Y m)
    (d : ↥(box m)) (c : Y) :
    wordWeight w a q T m x (Function.update z d c) =
      wordWeight w a q T m x z *
        eval (overwrite (box m) x z) (reverse w a q T (single T d.val (z d) c)) := by
  let X := overwrite (box m) x (fun _ => a)
  have he : overwrite (box m) X z = overwrite (box m) x z := by
    funext t
    by_cases ht : t ∈ box m <;> simp [X,overwrite,ht]
  have hh := hs.word_change m X z (ratio T m (overwrite (box m) X z) (Function.update z d c))
  rw [ratio_chain,he,single_ratio] at hh
  exact hh.symm

def increment (F : (Site → Y) → A) (x : Site → Y) (z : Word Y m)
    (d : ↥(box m)) (c : Y) :=
  F (evaluation d.val (overwrite (box m) x z) c) -
    F (evaluation d.val (overwrite (box m) x z) (z d))

theorem Origin.step (h : Origin w a q T F) (hs : Solved w a q T)
    (he : Resampling.RegularEnergy w a q) (ho : Odd n) (x : Site → Y)
    (z : Word Y m) (d : ↥(box m)) (c : Y) :
    wordWeight w a q T m x (Function.update z d c) =
      wordWeight w a q T m x z * expRing b (increment F x z d c) := by
  let X := overwrite (box m) x z
  let y := Projection.shift d.val X
  have hy : y 0 = z d := by simp [y,Projection.shift,X]
  have hu (t : Y) : evaluation d.val X t = Function.update y 0 t := by
    rw [evaluation]
    have hh : (fun j => X (j+d.val)) = y := funext fun i => congrArg X (add_comm _ _)
    rw [hh]
  have hi : increment F x z d c = F (Function.update y 0 c) - F y := by
    change F (evaluation d.val X c) - F (evaluation d.val X (z d)) = _
    rw [hu,hu,←hy,Function.update_eq_self]
  rw [word_step hs,hi,h y c,hy,←single_shift T d,←hs.shift he ho,shiftA_eval]

end UniqueCFT.Report.Arc.Output
end
