module

public import UniqueCFT.Lattice.Report.Ring
public import UniqueCFT.Lattice.Report.Seam.Safety

/-! The local ring estimate holds around any coarse cell. All translated
factors use the same underlying infinite-volume critical state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical

variable {ν : CriticalState} {D : ℕ} {a r ε η : ℝ} {z j : Site}
  {B C : Finset Site} {p f X Y L : SpinConfiguration → ℝ}
  {K : Site → SpinConfiguration → ℝ}

theorem CellFactor.locality (h : CellFactor ν a r D z L ε) : SpinLocal (cell D z) L := by
  obtain ⟨_, _, hs, hl, _⟩ := h
  exact hl.mono hs

theorem CellFactor.move (h : CellFactor ν a r D (z+j) L ε) :
    CellFactor ν a r D j (shiftReading (-(D • z)) L) ε := by
  obtain ⟨S, hS, hs, hl, hn, hf⟩ := h
  have he (T : Finset Site) :
      translate (-(D • z)) (translate (D • (z+j)) T) = translate (D • j) T := by
    ext i
    simp only [mem_translate, sub_neg_eq_add, smul_add, ← sub_sub, add_sub_cancel_right]
  have hc : translate (-(D • z)) (cell D (z+j)) = cell D j := he _
  refine ⟨translate (-(D • z)) S, ?_, ?_, hl.shift _, fun _ => hn _, ?_⟩
  · rw [← he (Annulus.core r a)]
    exact fun _ hx => mem_translate.mpr (hS (mem_translate.mp hx))
  · rw [← hc]
    exact fun _ hx => mem_translate.mpr (hs (mem_translate.mp hx))
  · exact (hf.translate hl (-(D • z))).mono (Finset.Subset.refl _) hc.subset le_rfl

theorem mem_centered {i : Site} :
    i ∈ translate (-(D • z)) (cell D (z+j)) ↔ i ∈ cell D j := by
  simp only [cell, mem_translate, sub_neg_eq_add, smul_add, ← sub_sub, add_sub_cancel_right]

theorem ScreensRing.centered (h : ScreensRing ν a r D ε η)
    (hk : ∀ j ∈ ring, CellFactor ν a r D (z+j) (K j) ε)
    (hB : ∀ i ∈ B, ∃ j ∈ box 1, i ∈ cell D (z+j))
    (hC : ∀ i ∈ C, ∀ j ∈ box 2, i ∉ cell D (z+j))
    (lp : SpinLocal B p) (lf : SpinLocal B f) (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (hp : ∀ σ, 0 ≤ p σ) (hf : ∀ σ, |f σ| ≤ 1) (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ, p σ * X σ * factors ring K σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ, p σ * Y σ * factors ring K σ ∂ν.val.toMeasure) :
    |weightedMean ν (fun σ => p σ * X σ * factors ring K σ) f -
      weightedMean ν (fun σ => p σ * Y σ * factors ring K σ) f| ≤ η := by
  let d := -(D • z)
  have hb : translate d B ⊆ (box 1).biUnion (cell D) := by
    intro i hi
    obtain ⟨j, hj, hx⟩ := hB _ (mem_translate.mp hi)
    exact Finset.mem_biUnion.mpr ⟨j, hj, mem_centered.mp (mem_translate.mpr hx)⟩
  have hc : ∀ i ∈ translate d C, i ∉ (box 2).biUnion (cell D) := by
    intro i hi hm
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hm
    exact hC _ (mem_translate.mp hi) j hj (mem_translate.mp (mem_centered.mpr hx))
  have hL := factors_local (S := fun j => cell D (z+j)) fun j hj => (hk j hj).locality
  have h₁ := (lp.product lx).product hL
  have h₂ := (lp.product ly).product hL
  have hX := hx'.trans_eq (h₁.integral_translate ν d).symm
  have hY := hy'.trans_eq (h₂.integral_translate ν d).symm
  rw [← shift_weightedMean ν d lf h₁, ← shift_weightedMean ν d lf h₂]
  exact h (K := fun j => shiftReading d (K j)) (fun j hj => (hk j hj).move) hb hc
    (lp.shift d) (lf.shift d) (lx.shift d) (ly.shift d)
    (fun _ => hp _) (fun _ => hf _) (fun _ => hx _) (fun _ => hy _) hX hY

end UniqueCFT.Report
end
