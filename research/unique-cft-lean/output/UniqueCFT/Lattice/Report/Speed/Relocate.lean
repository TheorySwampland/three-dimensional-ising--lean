module

public import UniqueCFT.Lattice.Report.Speed.Reverse
public import UniqueCFT.Lattice.Report.ReverseShift
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Abel

/-! Move one fine density or one gain derivative to the central block.
The gain derivative uses both the translated fine input and the
translated distinguished coarse letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

theorem source_shift {A : Type} [Fintype A] (w : Weight) (a : A) (h : Space A)
    (j d : Site) (z : Site → A) :
    source w a h (j+d) z = source w a h j (Projection.shift d z) := by
  have he : shift (j+d) z = shift j (Projection.shift d z) :=
    funext fun k => congrArg z (show k+(j+d) = d+(k+j) by abel)
  rw [source,source,he]

namespace Step

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)

theorem response_shift (x : Site → P.menu.A) (u h : Space P.menu.A) (i : Site)
    (z : Site → P.menu.A) :
    D.response x u h i z =
      D.response (Projection.shift i x) u h 0 (Projection.shift (n • i) z) := by
  have he : (fun k => z (Formula.offset n i k).val) =
      fun k => Projection.shift (n • i) z (Formula.offset n 0 k).val := by
    funext k
    change z (k.val + n • i) = z (n • i + (k.val + n • (0:Site)))
    rw [smul_zero,add_zero,add_comm]
  have hx : x i = Projection.shift i x 0 := by rw [Projection.shift,add_zero]
  rw [response,response,he,hx]

namespace Realized

variable {D} {W : Allowed P s} {Y : Allowed P (s*n)} (hy : D.Realized W Y)
    {C B : ℝ} {v : Weight} {f g : (Site → P.menu.A) → ℝ}

include hy

theorem moved (i : Site) (x : Site → P.menu.A) (hf : BoxBound v C f) (hg : BoxBound v B g)
    (he : ∀ z, g z = f (Projection.shift (n • i) z)) :
    D.reverse (W.radial w a) g x =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a f (Projection.shift i x) := by
  rw [hy.reverse_eq x hg,←hy.2,funext he]
  rw [funext he] at hg
  exact hy.1.reverse_shift a i x hf hg

theorem source_shift (h : Space P.menu.A) (j i : Site) (x : Site → P.menu.A) :
    D.reverse (W.radial w a) (source w a h (j+n • i)) x =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a
        (source w a h j) (Projection.shift i x) := by
  have hf (k : Site) := source_boxBound w a h k (n := latticeRadius k)
    (mem_box_iff_latticeRadius_le.mpr le_rfl)
  exact hy.moved i x (hf j) (hf (j+n • i)) (Radial.source_shift w a h j (n • i))

theorem response_shift (h : Space P.menu.A) (i : Site) (x : Site → P.menu.A) :
    D.reverse (W.radial w a) (D.response x (W.radial w a) h i) x =
      W.reverse D.positive (D.gain (W.radial w a)) D.slot a
        (D.response (Projection.shift i x) (W.radial w a) h 0) (Projection.shift i x) := by
  have : Nonempty P.menu.A := ⟨a⟩
  obtain ⟨_,hf⟩ := (D.response_reads (Projection.shift i x) (W.radial w a) h 0).boxBound w
  obtain ⟨_,hg⟩ := (D.response_reads x (W.radial w a) h i).boxBound w
  exact hy.moved i x hf hg (D.response_shift x (W.radial w a) h i)

end Realized
end Step
end UniqueCFT.Report.Radial
end
