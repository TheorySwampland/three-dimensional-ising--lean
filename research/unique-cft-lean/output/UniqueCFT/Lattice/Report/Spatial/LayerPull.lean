module

public import UniqueCFT.Lattice.Report.Null.RelabelMass
public import UniqueCFT.Lattice.Report.Projection.ReadPull
public import UniqueCFT.Lattice.Report.Insertion.EvenLayer
import Mathlib.Tactic.Ring

/-! The normalized action on the space of radial readings is a
difference of two bounded recodings. The second one changes the
letter at the origin before applying the same relabeling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Relabel

open QFTModel.Ising3D Radial Projection
open scoped Classical

variable {Y : Type} (r : Relabel Y) (w : Weight) (a : Y)

theorem table_box (m : ℕ) (x y : Site → Y) (h : ∀ i ∈ box m, x i = y i)
    (i : Site) (hi : i ∈ box m) : r.table x i = r.table y i :=
  congrArg r.letter (h _ (r.box_symm m i hi))

def turn : Recoding Y where
  act := r.table
  localize m x y := by
    rw [show around 0 m = box m by simp [around]]
    exact r.table_box m x y

def mark : Recoding Y where
  act x := r.table (Function.update x 0 a)
  localize m x y h := by
    apply r.turn.localize
    intro i hi
    by_cases he : i = 0
    · subst i
      rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne he,Function.update_of_ne he,h i hi]

variable [Fintype Y]

set_option synthInstance.maxHeartbeats 100000
def pull : Space Y →L[ℝ] Space Y := r.turn.pull w a - (r.mark a).pull w a

theorem pull_apply (u : Space Y) (n : ℕ) (y : Table Y n) :
    r.pull w a u n y = w.value^n * layer a
      (fun x => read w (r.table x) u - read w (r.table (Function.update x 0 a)) u) n y := by
  change r.turn.pull w a u n y - (r.mark a).pull w a u n y = _
  rw [Recoding.pull_apply,Recoding.pull_apply,← mul_sub]
  cases n with
  | zero => rfl
  | succ n =>
    apply congrArg (_ * ·)
    simp only [layer,turn,mark]
    ring

theorem read_pull (x : Site → Y) (u : Space Y) : read w x (r.pull w a u) =
    read w (r.table x) u - read w (r.table (Function.update x 0 a)) u := by
  rw [pull,sub_apply,map_sub,Recoding.read_pull,Recoding.read_pull]
  rfl

end UniqueCFT.Report.Null.Relabel
end
