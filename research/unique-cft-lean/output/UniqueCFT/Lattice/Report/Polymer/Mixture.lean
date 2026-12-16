module

public import UniqueCFT.Lattice.Report.Polymer.Anchor
public import UniqueCFT.Lattice.Report.Polymer.ExteriorFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Every positive mixture of exterior hidden states inherits the
same relative comparison. All costs stay independent of the strength
of the exterior conditioning. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open Response.Block (owner owner_mem owner_eq)
open Seam (cell)
open Entropy (Pattern)
open Radial.Step (input)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n j k : ℕ} {w : Radial.Weight} {a : P.menu.A}
    {D : Radial.Step P n w a} {r C δ ε : ℝ} {I J T : Finset Site}

namespace Frame

variable (F : Frame D s) (j : ℕ) (v : Radial.Space P.menu.A)
    (b : Site → P.menu.A) {U : Finset Site} {z : ℂ}

theorem controlled_pair (h : ∀ x, ‖z - F.output j (F.delta v) (letter D v) b x‖ ≤ C)
    (x : Cells P.menu.A s n) :
    Tracks z C (total (box j) (fun y => (F.paired j v b b y:ℂ)) x)
      (total (box j) (fun y => (F.paired j v b (substitute a b) y:ℂ)) x) := by
  have he := h x
  rw [F.output_eq,Complex.ofReal_div] at he
  have hp := F.sectionMass_pos j v b (substitute a b) x
  have hh := Tracks.of_quotient (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    Complex.ofReal_re]) (Complex.ofReal_ne_zero.mpr hp.ne') he
  simpa only [total,sectionMass,Complex.ofReal_sum] using hh

theorem outer_cancel (U : Finset Site) (c : Site → P.menu.A)
    (x : Cells P.menu.A s n) (d : ℝ) :
    (F.paired j v b c x : ℂ) * ((F.outerFactor j U (substitute a b) x * d : ℝ):ℂ) =
      ((F.fineMass U x * F.tilt j v c (microscope D s j x) * d : ℝ):ℂ) := by
  rw [← Complex.ofReal_mul,paired,fixedPrior,outerFactor]
  apply congrArg Complex.ofReal
  have hp := F.priorFactor_pos j (substitute a b) x
  have hq := F.system.mass_pos (box (j+3)) (substitute a b) (F.system.pins ∅ x)
  field_simp

theorem mixture (hU : box (j+3) ⊆ U)
    (h : ∀ x, ‖z - F.output j (F.delta v) (letter D v) b x‖ ≤ C)
    {d : Cells P.menu.A s n → ℝ}
    (hd : ∀ x, 0 ≤ d x)
    (he : ∀ x y, (∀ i, i ∉ box j → x i = y i) → d x = d y)
    (x : Cells P.menu.A s n) :
    Tracks z C
      (total U (fun y => ((F.fineMass U y * F.tilt j v b (microscope D s j y) * d y : ℝ):ℂ)) x)
      (total U (fun y => ((F.fineMass U y *
        F.tilt j v (substitute a b) (microscope D s j y) * d y : ℝ):ℂ)) x) := by
  have hj : box j ⊆ U := fun _ hi => hU (mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega)))
  refine Tracks.extend hj ?_ x
  intro y
  have hh := Tracks.attach (v := fun y => F.outerFactor j U (substitute a b) y * d y)
    (F.controlled_pair j v b h)
    (fun y => mul_nonneg (F.outerFactor_pos _ _ _ _).le (hd y))
    (fun u v' e => congrArg₂ (· * ·) (F.outerFactor_independent hU _ u v' e) (he u v' e)) y
  simpa only [F.outer_cancel] using hh

end Frame

end UniqueCFT.Report.Polymer
end
