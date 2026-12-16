module

public import UniqueCFT.Lattice.Report.Automatic
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! All positive cylinder readings of the unconditioned fine table are
approximated by a finite evaluation of the one-site specification. The
box size is uniform over the microscopic width and all allowed rules. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open Response.Block (entries Table panel panel_subset)
open Instrument (region restrictReading)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s m l d : ℕ} {ε : ℝ}

theorem buffer_subset (d : ℕ) (hm : m ≤ l) : Seam.cell m 0 ⊆ buffer d l := by
  apply Finset.Subset.trans _ (buffer_central d l)
  intro x hx
  refine Seam.mem_cell.mpr fun j => ?_
  have hy := Seam.mem_cell.mp hx j
  simp only [smul_zero, sub_zero] at hy ⊢
  omega

namespace Allowed

variable (W : Allowed P s)

theorem central_comparison (h : Shield ν d ε) (hl : 0 < l) (hm : m ≤ l)
    (f : Table m P.menu.A → ℝ) (hf : ∀ x, 0 ≤ f x)
    (a : Site → P.menu.A) (anchor : ↥(buffer d l) → P.menu.A) :
    (region W.conditional (buffer d l) a anchor).mean
      (restrictReading (buffer_subset d hm) f) ∈
      Set.Icc ((1-ε) * ((entries W.copies m).law ν.val).mean f)
        ((1+ε) * ((entries W.copies m).law ν.val).mean f) := by
  let E := Outside.cube (buffer d l)
  refine isClosed_Icc.mem_of_tendsto (W.limit.block_mean E a anchor
    (restrictReading (buffer_subset d hm) f)) (.of_forall fun k => ?_)
  rw [Instrument.block_mean_projection]
  refine h.conditioned (Nat.mul_pos W.pos hl) W.copies (entries W.copies m) f hf
    (E.cells k) a ?_ (fun z hz _ hx => buffer_outside (Finset.disjoint_left.mp (E.avoids k) hz)
      (W.copies_sites z hx))
  intro x hx
  obtain ⟨i, _, hx⟩ := Finset.mem_biUnion.mp hx
  have hi : i.val ∈ Seam.cell l 0 := by
    refine Seam.mem_cell.mpr fun j => ?_
    have hy := Seam.mem_cell.mp i.property j
    simp only [smul_zero, sub_zero] at hy ⊢
    omega
  have hh : x ∈ panel s l := Finset.mem_biUnion.mpr ⟨i.val, hi, W.copies_sites i.val hx⟩
  exact mem_box_iff_latticeRadius_le.mp (panel_subset s hl hh)

theorem central_atom (h : Shield ν d ε) (he : 0 < ε) (x : Table m P.menu.A)
    (a : Site → P.menu.A) (anchor : ↥(buffer d (m+1)) → P.menu.A) :
    |(region W.conditional (buffer d (m+1)) a anchor).mean
      (restrictReading (buffer_subset d (Nat.le_succ m)) (fun y => if y = x then 1 else 0)) -
      ((entries W.copies m).law ν.val).mass x| ≤ ε := by
  let f := fun y : Table m P.menu.A => if y = x then (1:ℝ) else 0
  have hv := W.central_comparison h (Nat.succ_pos m) (Nat.le_succ m) f
    (fun y => by unfold f; split <;> norm_num) a anchor
  let q := (entries W.copies m).law ν.val
  have hx : q.mean f = q.mass x := by simp [Law.mean,f]
  change _ ∈ Set.Icc ((1-ε) * q.mean f) ((1+ε) * q.mean f) at hv
  rw [hx] at hv
  have hu := mul_le_of_le_one_right he.le (q.le_one x)
  exact abs_le.mpr ⟨by linarith only [hv.1, hu], by linarith only [hv.2, hu]⟩

end Allowed
end UniqueCFT.Report
end
