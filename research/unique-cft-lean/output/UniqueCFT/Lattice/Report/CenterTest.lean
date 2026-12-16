module

public import UniqueCFT.Lattice.Report.Walk
import NonzeroQFT.AtlasUpperCubeGeometry

/-! A single arbitrary target cell and an arbitrary surrounding box
of outcomes. The comparison is uniform over all common outcomes and
all compatible exterior histories. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Reach

open Mixing MeasureTheory QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical

variable {ν : CriticalState} {a r ε : ℝ} {D n : ℕ} {z : Site} {C : Finset Site}
  {X Y f : SpinConfiguration → ℝ} {K : Site → SpinConfiguration → ℝ}

private theorem shifted_away
    (hc : ∀ i ∈ C, i ∉ (around z n).biUnion (cell D)) :
    ∀ i ∈ translate (-(D • z)) C, i ∉ (box n).biUnion (cell D) := by
  intro i hi h
  obtain ⟨j, hj, he⟩ := Finset.mem_biUnion.mp h
  exact hc _ (mem_translate.mp hi) (Finset.mem_biUnion.mpr
    ⟨z+j, Finset.mem_image_of_mem (fun j => z+j) hj, mem_translate.mp (mem_centered.mpr he)⟩)

private theorem shifted_test (hf : SpinLocal (cell D z) f) :
    SpinLocal ((box 0).biUnion (cell D)) (shiftReading (-(D • z)) f) := by
  refine (hf.shift _).mono ?_
  intro i hi
  have hx : i ∈ cell D 0 := mem_centered (z := z) |>.mp (by rw [add_zero]; exact hi)
  have hz : (0 : Site) ∈ box 0 := mem_box_iff_latticeRadius_le.mpr
    (latticeRadius_eq_zero.mpr rfl).le
  exact Finset.mem_biUnion.mpr ⟨0, hz, hx⟩

private theorem shifted_weight (z : Site) (n D : ℕ) (X : SpinConfiguration → ℝ)
    (K : Site → SpinConfiguration → ℝ) :
    shiftReading (-(D • z)) (fun σ => X σ * factors (around z n) K σ) =
      fun σ => shiftReading (-(D • z)) X σ *
        factors (box n) (fun i => shiftReading (-(D • z)) (K (z+i))) σ := by
  funext σ
  simp only [shiftReading, factors, around,
    Finset.prod_image (show Set.InjOn (fun i => z+i) (box n) from fun _ _ _ _ e => add_left_cancel e)]

theorem center (ha : 0 < a) (hd : a * (D : ℝ) = 1)
    (hr : 0 < r) (hr' : r < 1/2) (he : 0 ≤ ε)
    (h : ScreensRing ν a r D ε rate)
    (hk : ∀ i ∈ around z n, CellFactor ν a r D i (K i) ε)
    (hc : ∀ i ∈ C, i ∉ (around z n).biUnion (cell D))
    (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ, X σ * factors (around z n) K σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ, Y σ * factors (around z n) K σ ∂ν.val.toMeasure)
    (lf : SpinLocal (cell D z) f) (hf : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * factors (around z n) K σ) f -
      weightedMean ν (fun σ => Y σ * factors (around z n) K σ) f| ≤ budget 0 (box n) (box n) := by
  let d := -(D • z)
  let L := fun i => shiftReading d (K (z+i))
  have hL (i) (hi : i ∈ box n) : CellFactor ν a r D i (L i) ε :=
    (hk _ (Finset.mem_image_of_mem (fun j => z+j) hi)).move
  have hrdy : Ready ν a r D 0 ε (box n) (box n) L :=
    Ready.initial (fun i hi => (hL i hi).locality) (fun i hi => (hL i hi).choose_spec.2.2.2.1)
      (fun i hi _ => hL i hi)
  have hl := factors_local (S := cell D) (K := K) (I := around z n)
    fun i hi => (hk i hi).locality
  have hp := hx'.trans_eq ((lx.product hl).integral_translate ν d).symm
  have hq := hy'.trans_eq ((ly.product hl).integral_translate ν d).symm
  rw [← shift_weightedMean ν d lf (lx.product hl), ← shift_weightedMean ν d lf (ly.product hl)]
  unfold d at hp hq ⊢
  rw [shifted_weight] at hp hq
  rw [shifted_weight, shifted_weight]
  exact explore ha hd hr hr' he h hrdy (shifted_away hc)
    (lx.shift d) (ly.shift d) (fun _ => hx _) (fun _ => hy _) hp hq
    (shifted_test lf) (fun _ => hf _)

end UniqueCFT.Report.Reach
end
