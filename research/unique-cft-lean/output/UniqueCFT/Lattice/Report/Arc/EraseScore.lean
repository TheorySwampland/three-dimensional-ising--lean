module

public import UniqueCFT.Lattice.Report.Arc.ScoreZero
public import UniqueCFT.Lattice.Report.Arc.WordLaw
import NonzeroQFT.AtlasUpperCubeGeometry

/-! An observed-letter derivative disappears on resampling any word
containing the letter. Thus it is invisible to every invariant readout. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n k : ℕ} {b : Base A} [FiniteDimensional ℝ B]

open Posterior (Solved WordLaw reverse ratio)
open Instrument (overwrite)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

namespace Differential

variable {D : Differential A B} {c : Base B} {T : Reading b n Y}
    {w : Weight} {a : Y} {q u : B ⊗[ℝ] Space Y} {i : Site}
    (h : Solved w a q (T.project c D.project)) (hw : WordLaw w a q u (T.project c D.project))

include h hw

theorem project_insertion (hi : i ∈ box k) (J : Local B Y) :
    Resampling.project c w a u k
      (D.insertion c T (reverse w a q (T.project c D.project)) i J) = 0 := by
  let U := T.project c D.project
  let R := reverse w a q U
  apply eval_ext
  intro x
  have hs := congrArg (fun F => eval x (R F)) (D.word_insertion c T hi x J)
  simp only [map_sum,map_zero] at hs
  rw [Resampling.project_apply,map_zero]
  simp only [eval_insertion,hw.change h,←Finset.mul_sum]
  exact (congrArg (Resampling.mass c w a u k x ((box k).restrict x) * ·) hs).trans (mul_zero _)

theorem read_insertion {Z : Type} [AddCommGroup Z] [Module B Z]
    (L : Local B Y →ₗ[B] Z) (hl : ∀ m F, L (Resampling.project c w a u m F) = L F)
    (i : Site) (J : Local B Y) :
    L (D.insertion c T (reverse w a q (T.project c D.project)) i J) = 0 := by
  rw [←hl (latticeRadius i),project_insertion h hw
    (mem_box_iff_latticeRadius_le.mpr le_rfl),map_zero]

end Differential

end UniqueCFT.Report.Arc
end
