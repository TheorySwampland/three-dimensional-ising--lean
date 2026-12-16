module

public import UniqueCFT.Lattice.Report.ConditionalComparison
public import UniqueCFT.Lattice.Report.Response.Block.Calibration
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Calibration from a finite table of conditional probabilities.
The exterior of the calibration box may be fixed to any configuration.
The box size in fine cells is independent of the microscopic width and
of the preceding channel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open Response.Block (entries U panel panel_subset)
open Instrument (KernelLimit blockLaw region restrictReading)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n d : ℕ} {ε r : ℝ}

/-- The central input cells together with a fixed multiple of the
block radius. -/
def buffer (d n : ℕ) : Finset Site := Seam.cell n 0 ∪ box (d*n)

theorem buffer_central (d n : ℕ) : Seam.cell n 0 ⊆ buffer d n :=
  Finset.subset_union_left

theorem buffer_outside {x z : Site} (hz : z ∉ buffer d n) (hx : x ∈ Seam.cell s z) :
    d * (s*n) ≤ latticeRadius x := by
  have he : d*n < latticeRadius z := lt_of_not_ge fun h =>
    hz (Finset.mem_union_right _ (mem_box_iff_latticeRadius_le.mpr h))
  have hh := Nat.mul_le_mul_left s he
  rw [Nat.mul_succ, Nat.mul_left_comm] at hh
  have := (Seam.cell_bounds hx).2
  omega

def squareReading {A : Type} (p : NormalizationTest) (H : A → ℝ) (d n : ℕ)
    (x : ↥(buffer d n) → A) : ℝ :=
  restrictReading (buffer_central d n) (fun y => (U n p.test H y)^2) x

/-- A scalar computed from the single-letter specification at a
prescribed exterior. The interior reference pattern is arbitrary. -/
def boxSecond {A : Type} [Fintype A] (p : NormalizationTest) (H : A → ℝ) (d n : ℕ)
    (Q : Site → (Site → A) → Law A) (a : Site → A) (anchor : ↥(buffer d n) → A) : ℝ :=
  (region Q (buffer d n) a anchor).mean (squareReading p H d n)

def boxGain {A : Type} [Fintype A] (p : NormalizationTest) (H : A → ℝ) (d n : ℕ)
    (Q : Site → (Site → A) → Law A) (a : Site → A) (anchor : ↥(buffer d n) → A) : ℝ :=
  (Real.sqrt (boxSecond p H d n Q a anchor))⁻¹

namespace Allowed

variable (W : Allowed P s)

theorem entries_inside (hn : 0 < n) (x : Site) (hx : x ∈ (entries W.copies n).sites) :
    latticeRadius x ≤ s*n := by
  obtain ⟨i, _, h⟩ := Finset.mem_biUnion.mp hx
  have hh : x ∈ panel s n := Finset.mem_biUnion.mpr
    ⟨i.val,i.property,W.copies_sites i.val h⟩
  exact mem_box_iff_latticeRadius_le.mp (panel_subset s hn hh)

theorem finite_second (h : Shield ν d ε) (hn : 0 < n) {t : Finset Site}
    (ht : Disjoint t (buffer d n)) (a : Site → P.menu.A) :
    (blockLaw W.copies ν.val (buffer d n) t a).mean (squareReading p P.menu.mark d n) ∈
      Set.Icc ((1-ε) * W.second n) ((1+ε) * W.second n) := by
  unfold squareReading
  rw [Instrument.block_mean_projection]
  exact h.conditioned (Nat.mul_pos W.pos hn) W.copies (entries W.copies n)
    (fun y => (U n p.test P.menu.mark y)^2) (fun _ => sq_nonneg _) t a
    (W.entries_inside hn) (fun z hz _ hx => buffer_outside
      (Finset.disjoint_left.mp ht hz) (W.copies_sites z hx))

theorem box_second (h : Shield ν d ε) (hn : 0 < n)
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} (hq : KernelLimit W.copies ν.val Q)
    (a : Site → P.menu.A) (anchor : ↥(buffer d n) → P.menu.A) :
    boxSecond p P.menu.mark d n Q a anchor ∈
      Set.Icc ((1-ε) * W.second n) ((1+ε) * W.second n) := by
  let E := Outside.cube (buffer d n)
  exact isClosed_Icc.mem_of_tendsto (hq.block_mean E a anchor (squareReading p P.menu.mark d n))
    (.of_forall fun k => W.finite_second h hn (E.avoids k) a)

end Allowed

/-- The gain calculation uses no microscopic information. Its relative
accuracy is certified against the true magnetic response, uniformly in
the fixed exterior letters. -/
theorem Protocol.box_calibration (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) (he : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ᶠ n : ℕ in atTop, ∀ s, ∀ W : Allowed P s,
      ∀ Q, KernelLimit W.copies ν.val Q → ∀ a anchor,
      0 < boxSecond p P.menu.mark d n Q a anchor ∧
      |boxGain p P.menu.mark d n Q a anchor / W.referenceGain n - 1| ≤ ε := by
  obtain ⟨δ, hd, _, hc⟩ := P.calibration hr hf he
  obtain ⟨d, hd', h⟩ := exists_shield ν hd
  refine ⟨d, hd', ?_⟩
  filter_upwards [eventually_gt_atTop 0, hc] with n hn hc' s W Q hq a anchor
  have hb := W.box_second h hn hq a anchor
  exact (hc' s W).2.2 _ hb.1 hb.2

end UniqueCFT.Report
end
