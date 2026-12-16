module

public import UniqueCFT.Lattice.Report.Gauge.Record
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Screening of the unobserved center in a mixed record.
The outer weight can include arbitrary positive microscopic evidence
supported in the complement of the comparison region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

theorem zero_mem (n : ℕ) : (0 : Site) ∈ box n :=
  mem_box_iff_latticeRadius_le.mpr ((latticeRadius_eq_zero.mpr rfl).le.trans (Nat.zero_le _))

theorem around_zero (n : ℕ) : around 0 n = box n := by
  ext i
  rw [mem_around,sub_zero]
  exact mem_box_iff_latticeRadius_le.symm

abbrev flux (n : ℕ) := Reach.budget 0 (box n) (box n)

theorem flux_nonneg (n : ℕ) : 0 ≤ flux n := Reach.budget_nonneg _ _ _

private theorem away (h : Disjoint T (region D (around z n))) :
    ∀ e ∈ translate (-(D • z)) T, e ∉ region D (box n) := by
  intro e he hy
  obtain ⟨j,hj,hx⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp h (mem_translate.mp he) (Finset.mem_biUnion.mpr
    ⟨z+j, Finset.mem_image_of_mem (fun j => z+j) hj, mem_translate.mp (mem_centered.mpr hx)⟩)

private theorem shifted (hf : SpinLocal (cell D z) F) :
    SpinLocal (region D (box 0)) (shiftReading (-(D • z)) F) := by
  refine (hf.shift _).mono ?_
  intro e he
  apply region_cell D (zero_mem 0)
  exact mem_centered (z := z) |>.mp (by rw [add_zero]; exact he)

private theorem shifted_record (K : Tags P D) (x : Site → P.menu.A)
    (z : Site) (n : ℕ) (X : Reading) :
    shiftReading (-(D • z)) (fun σ => X σ * record K x ((around z n).erase z) σ) =
      fun σ => shiftReading (-(D • z)) X σ *
        factors (box n) (fun i => if i = 0 then fun _ => 1 else
          shiftReading (-(D • z)) (atom (K (z+i)) (z+i) (x (z+i)))) σ := by
  have he : (around z n).erase z = ((box n).erase 0).image (fun i => z+i) := by
    ext i
    rw [Finset.mem_erase,mem_around,Finset.mem_image]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨i-z, Finset.mem_erase.mpr ⟨sub_ne_zero.mpr h,
        mem_box_iff_latticeRadius_le.mpr h'⟩, add_sub_cancel _ _⟩
    · rintro ⟨j,hj,rfl⟩
      obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
      simpa using And.intro hj (mem_box_iff_latticeRadius_le.mp hj')
  funext σ
  simp only [record,shiftReading, factors, he,
    Finset.prod_image (show Set.InjOn (fun i => z+i) ((box n).erase 0) from
      fun _ _ _ _ e => add_left_cancel e)]
  congr 1
  rw [← Finset.prod_erase_mul (box n) _ (zero_mem n), ite_eq_left rfl, mul_one]
  exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1]; rfl

set_option maxHeartbeats 600000 in
theorem screen (K : Tags P D) (x : Site → P.menu.A)
    (hx : Positive T X) (hy : Positive U Y)
    (hd : Disjoint T (region D (around z n))) (he : Disjoint U (region D (around z n)))
    (hf : SpinLocal (cell D z) F) (hu : ∀ σ, |F σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * record K x ((around z n).erase z) σ) F -
      weightedMean ν (fun σ => Y σ * record K x ((around z n).erase z) σ) F| ≤ flux n := by
  let d := -(D • z)
  let L : Site → Reading := fun i => if i = 0 then fun _ => 1 else
    shiftReading d (atom (K (z+i)) (z+i) (x (z+i)))
  have hl (i : Site) (hi : i ≠ 0) :
      CellFactor ν (D:ℝ)⁻¹ P.r D i (L i) (Reach.rate/196) := by
    rw [show L i = _ from ite_eq_right hi]
    exact ((K (z+i)).admissible (z+i) (x (z+i))).move
  have hrdy : Reach.Ready ν (D:ℝ)⁻¹ P.r D 0 (Reach.rate/196) (box n) (box n) L := by
    refine Reach.Ready.initial ?_ ?_ ?_
    · intro i _
      by_cases hi : i = 0
      · simp only [L, ite_eq_left hi]
        exact fun _ _ _ => rfl
      exact (hl i hi).locality
    · intro i _ σ
      by_cases hi : i = 0
      · simp [L,hi]
      exact (hl i hi).choose_spec.2.2.2.1 σ
    · exact fun i _ hi => hl i (by rintro rfl; exact hi (zero_mem 0))
  have hw := record_positive K x ((around z n).erase z)
  have hp := ((hx.product hw).mass_pos ν).trans_eq
    ((hx.product hw).support.integral_translate ν d).symm
  have hq := ((hy.product hw).mass_pos ν).trans_eq
    ((hy.product hw).support.integral_translate ν d).symm
  rw [← shift_weightedMean ν d hf (hx.product hw).support,
    ← shift_weightedMean ν d hf (hy.product hw).support]
  unfold d at hp hq ⊢
  rw [shifted_record] at hp hq
  rw [shifted_record,shifted_record]
  have := (K z).pos
  exact Reach.explore (by positivity) (inv_mul_cancel₀ (by positivity)) P.positive
    (P.width.trans (P.buffer.trans P.inside)) (by have := Reach.rate_pos; positivity)
    (K z).applies.2.1 hrdy (away (Finset.disjoint_union_left.mpr ⟨hd,he⟩))
    ((hx.support.mono Finset.subset_union_left).shift d)
    ((hy.support.mono Finset.subset_union_right).shift d)
    (fun _ => (hx.pos _).le) (fun _ => (hy.pos _).le) hp hq
    (shifted hf) (fun _ => hu _)

end UniqueCFT.Report.Gauge
end
