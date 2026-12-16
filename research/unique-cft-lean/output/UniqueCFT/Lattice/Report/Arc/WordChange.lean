module

public import UniqueCFT.Lattice.Report.Arc.WordRatio
public import UniqueCFT.Lattice.Report.Arc.EraseIdentity
public import UniqueCFT.Lattice.Report.Arc.CoordinateLimit
public import UniqueCFT.Lattice.Report.Arc.PosteriorReverse

/-! Passing word changes and the erased-box formula to the full
posterior. Each term has a separate real-coordinate limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial Instrument Filter
open Null.Resampling (Word)
open scoped Classical TensorProduct Topology

variable {Y A : Type} [Fintype Y] [CommRing A] [Algebra ℝ A]
    {B : Null.Base A} {n m j : ℕ}
    {w : Weight} {a : Y} {q : A ⊗[ℝ] Space Y} {T : Reading B n Y}

def wordWeighted (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (j m : ℕ) (x e : Site → Y) (f : (Site → Y) → A) :=
  ∑ v : Word Y m, expect w a q T j x e (wordOdds T m x v) *
    expect w a q T j (overwrite (box m) x v) e f

theorem weighted_eq (hm : m ≤ j) (x e : Site → Y) (f : (Site → Y) → A) :
    wordWeighted w a q T j m x e f =
      normFactor w a q T j x e * (∑ v : Word Y m,
        partition w a q T j (overwrite (box m) x v) e *
          expect w a q T j (overwrite (box m) x v) e f) := by
  simp only [wordWeighted,odds_expect T w a q hm,Finset.mul_sum,mul_assoc]

theorem weighted_hidden (hc : Resampling.Compatible w a q) (ho : Odd n)
    (hm : m ≤ j) (x e : Site → Y) (f : (Site → Y) → A) :
    wordWeighted w a q T j m x e f =
      wordWeighted w a q T j m x e (hidden w a q B (n*m) f) := by
  rw [weighted_eq hm,weighted_eq hm,erase_identity w a q T hc ho hm]

variable [FiniteDimensional ℝ A]

def weighReverse (w : Weight) (a : Y) (q : A ⊗[ℝ] Space Y) (T : Reading B n Y)
    (m : ℕ) (x : Site → Y) (f : Local A Y) :=
  ∑ v : Word Y m, eval x (reverse w a q T (ratio T m x v)) *
    eval (overwrite (box m) x v) (reverse w a q T f)

namespace Solved

variable (h : Solved w a q T)
include h

theorem odds_limit (m : ℕ) (x e : Site → Y) (v : Word Y m) :
    RowLimit (fun j => expect w a q T j x e (wordOdds T m x v))
      (eval x (reverse w a q T (ratio T m x v))) := by
  intro l
  simpa only [eval_ratio] using h.limit (ratio T m x v) x e l

theorem word_change (m : ℕ) (x : Site → Y) (v : Word Y m) (f : Local A Y) :
    eval x (reverse w a q T (ratio T m x v)) *
      eval (overwrite (box m) x v) (reverse w a q T f) =
    eval x (reverse w a q T (prod A Y f (ratio T m x v))) := by
  have ht := (h.odds_limit m x x v).mul
    (show RowLimit _ _ from h.limit f (overwrite (box m) x v) x)
  refine RowLimit.unique (ht.congr ?_) (h.limit (prod A Y f (ratio T m x v)) x x)
  filter_upwards [eventually_ge_atTop m] with j hj
  simp only [eval_prod,eval_ratio]
  exact reweight T w a q hj x x v _

theorem weighted_limit (m : ℕ) (x e : Site → Y) (f : Local A Y) :
    RowLimit (fun j => wordWeighted w a q T j m x e (fun y => eval y f))
      (weighReverse w a q T m x f) :=
  RowLimit.sum (fun v : Word Y m => (h.odds_limit m x e v).mul
    (show RowLimit _ _ from h.limit f (overwrite (box m) x v) e))

theorem weighted_project (hc : Resampling.Compatible w a q) (ho : Odd n)
    (m : ℕ) (x : Site → Y) (f : Local A Y) :
    weighReverse w a q T m x f =
      weighReverse w a q T m x (Resampling.project B w a q (n*m) f) := by
  refine RowLimit.unique ((h.weighted_limit m x x f).congr ?_)
    (h.weighted_limit m x x (Resampling.project B w a q (n*m) f))
  filter_upwards [eventually_ge_atTop m] with j hj
  rw [weighted_hidden hc ho hj,hidden_eval]

end Solved
end UniqueCFT.Report.Arc.Posterior
end
