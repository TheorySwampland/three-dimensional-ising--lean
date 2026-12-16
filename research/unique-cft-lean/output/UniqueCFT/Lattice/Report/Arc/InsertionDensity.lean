module

public import UniqueCFT.Lattice.Report.Arc.Output.Relabel
public import UniqueCFT.Lattice.Report.Arc.EraseScore
public import UniqueCFT.Lattice.Report.Arc.StationaryRows

/-! The one-letter insertion has mean zero and inherits the
zero-centered symmetries of the reporting rule. In particular the
gain contribution is an even scalar density for the actual protocol. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] {n : ℕ} {b : Base A} [FiniteDimensional ℝ B]
    {r : Relabel Y} {ho : Odd n}

namespace Differential

variable (D : Differential A B) (c : Base B) {T : Reading b n Y}

theorem insertion_relabel_zero (ht : T.Equivariant r ho)
    {R : Module.End B (Local B Y)} (hR : ∀ J, r.reading.baseChange B (R J) =
      R (r.reading.baseChange B J)) :
    r.reading.baseChange B (D.insertion c T R 0 (unit B Y)) =
      D.insertion c T R 0 (unit B Y) := by
  have he (y : Y) : r.reading.baseChange B (prod B Y (unit B Y)
      (D.fineScore c T 0 (r.letter y))) =
        prod B Y (unit B Y) (D.fineScore c T 0 y) := by
    refine eval_ext fun x => ?_
    rw [Relabel.reading_eval,eval_prod,eval_prod,eval_unit,eval_unit,D.eval_fineScore,
      D.eval_fineScore,Output.observed_zero r ho,logScore,logScore,ht]
  refine eval_ext fun x => ?_
  rw [Relabel.reading_eval,D.eval_insertion,D.eval_insertion,Output.table_zero,
    ←Relabel.reading_eval,hR,he]

open Spatial
open Posterior (Solved WordLaw reverse)

variable [FiniteDimensional ℝ A]
    {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {S : Step P n w a} {q : A ⊗[ℝ] Space P.menu.A}

theorem insertion_density (M : MenuAction Cube.action P.menu) (ho : Odd n)
    {v : B ⊗[ℝ] Space P.menu.A} {ℓ : Local B P.menu.A →ₗ[B] B}
    (h : Solved w a v ((report b S q).project c D.project))
    (hw : WordLaw w a v v ((report b S q).project c D.project))
    (hs : SymmetricRows (reverse w a v ((report b S q).project c D.project))
      ℓ P.menu.flip (M.act Cube.negative))
    (hℓ : ∀ k X, ℓ (Resampling.project c w a v k X) = ℓ X) :
    ScalarDensity ℓ P.menu.flip (M.act Cube.negative)
      (D.insertion c (report b S q)
        (reverse w a v ((report b S q).project c D.project)) 0 (unit B P.menu.A)) := by
  refine ⟨read_insertion h hw ℓ hℓ 0 _,?_,?_⟩
  · rw [←Relabel.spin_reading P.menu.flip P.menu.involutive]
    exact D.insertion_relabel_zero c (report_spin b S q ho) hs.reverse_spin
  rw [←Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
  refine D.insertion_relabel_zero c (report_spatial b S q ho M Cube.negative) ?_
  rw [Cube.action.relabel_inversion M.act Cube.negative Cube.motion_negative]
  exact hs.reverse_invert

end Differential

end UniqueCFT.Report.Arc
end
