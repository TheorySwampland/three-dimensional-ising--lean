module

public import UniqueCFT.Lattice.Report.Arc.WordChange

/-! Express the output specification through the conditional word
ratios. This turns the finite erased-box formula into the full
disintegration identity for the posterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Instrument Radial
open Null.Resampling (Word)
open scoped Classical TensorProduct

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {B : Null.Base A} {n : ℕ}
    {w : Weight} {a : Y} {q u : A ⊗[ℝ] Space Y} {T : Reading B n Y}

def WordLaw (w : Weight) (a : Y) (q u : A ⊗[ℝ] Space Y) (T : Reading B n Y) : Prop :=
  ∀ (m : ℕ) (x : Site → Y) (v : Word Y m),
    Resampling.mass B w a u m x v =
      Resampling.mass B w a u m x ((box m).restrict x) *
        eval x (reverse w a q T (ratio T m x v))

theorem WordLaw.change (hu : WordLaw w a q u T) (h : Solved w a q T)
    (m : ℕ) (x : Site → Y) (v : Word Y m) (f : Local A Y) :
    Resampling.mass B w a u m x v *
      eval (overwrite (box m) x v) (reverse w a q T f) =
      Resampling.mass B w a u m x ((box m).restrict x) *
        eval x (reverse w a q T (prod A Y f (ratio T m x v))) := by
  rw [hu m x v,mul_assoc,h.word_change m x v f]

theorem WordLaw.sum (hu : WordLaw w a q u T) (m : ℕ) (x : Site → Y) (f : Local A Y) :
    eval x (Resampling.project B w a u m (reverse w a q T f)) =
      Resampling.mass B w a u m x ((box m).restrict x) * weighReverse w a q T m x f := by
  rw [Resampling.project_apply,weighReverse,Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [hu m x v,mul_assoc]

theorem WordLaw.project_reverse (hu : WordLaw w a q u T)
    (h : Solved w a q T) (hc : Resampling.Compatible w a q) (ho : Odd n)
    (m : ℕ) (f : Local A Y) :
    Resampling.project B w a u m (reverse w a q T f) =
      Resampling.project B w a u m (reverse w a q T (Resampling.project B w a q (n*m) f)) := by
  exact eval_ext fun x => by rw [hu.sum,hu.sum,h.weighted_project hc ho]

end UniqueCFT.Report.Arc.Posterior
end
