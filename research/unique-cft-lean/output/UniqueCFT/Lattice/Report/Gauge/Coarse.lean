module

public import UniqueCFT.Lattice.Report.Gauge.Shell
public import UniqueCFT.Lattice.Report.Gauge.Budget
public import UniqueCFT.Lattice.Report.Gauge.Replace
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring

/-! The cost of changing an arbitrarily large common coarse exterior.
A tiny central test offers a second bound, reducing the total cost by
dominated convergence. -/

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

abbrev collar (j : ℕ) := (box j).erase (0:Site)

theorem collar_subset (j : ℕ) : collar j ⊆ box j := Finset.erase_subset _ _

theorem collar_away (D j : ℕ) : Disjoint (region D (collar j)) (cell D 0) :=
  region_away D (Finset.notMem_erase _ _)

theorem boxes (h : k ≤ j) : box k ⊆ box j :=
  fun _ hi => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hi).trans h)

theorem contrast_box (K : Tags P D) (x : Site → P.menu.A)
    (hx : Positive T X) (hd : Disjoint T (region D (box k))) (h₀ : 0 ∉ I)
    (hi : collar k ⊆ I) (he : Disjoint U (region D (box k)))
    (hf : SpinLocal (cell D 0) F) (hu : ∀ σ, |F σ| ≤ 1) :
    Contrast ν (fun σ => X σ * record K x I σ) F U (3 * flux k) := by
  refine contrast_front (n := k) K x hx ?_ h₀ ?_ ?_ hf hu <;>
    rwa [around_zero]

theorem contrast_collar (K : Tags P D) (x : Site → P.menu.A)
    (hx : Positive T X) (hd : Disjoint T (region D (box j)))
    (hf : SpinLocal (cell D 0) F) (hu : ∀ σ, |F σ| ≤ 1) (hz : z ∈ collar j) :
    Contrast ν (fun σ => X σ * record K x ((collar j).erase z) σ) F (cell D z) (loss 1 z) := by
  obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hz
  have h₀ : 0 < latticeRadius z := Nat.pos_of_ne_zero (mt latticeRadius_eq_zero.mp hne)
  have hk : depth 1 z < latticeRadius z := by unfold depth; rw [Nat.div_one]; omega
  have hn := boxes (hk.le.trans (mem_box_iff_latticeRadius_le.mp hj))
  have hne' : z ∉ box (depth 1 z) := fun h => hk.not_ge (mem_box_iff_latticeRadius_le.mp h)
  refine contrast_box K x hx (hd.mono_right (region_mono D hn)) ?_ ?_
    (region_away D hne').symm hf hu
  · exact fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
  · intro i hi
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hi
    exact Finset.mem_erase.mpr ⟨fun e => hne' (e ▸ h₂),Finset.mem_erase.mpr ⟨h₁,hn h₂⟩⟩

theorem coarse (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2) (ht : 0 ≤ t)
    (hx : Positive T X) (hd : Disjoint T (region D (box j)))
    (hf : SpinLocal (cell D 0) F) (hu : ∀ σ, |F σ| ≤ 1)
    {W V : Allowed P D} (hδ : 0 ≤ δ) (hl : Restart.LetterClose W V δ)
    (x : Site → P.menu.A)
    (hb : ∀ z ∈ collar j, ∀ K : Tags P D,
      Contrast ν (fun σ => X σ * record K x ((collar j).erase z) σ) F (cell D z) t) :
    |weightedMean ν (fun σ => X σ * Instrument.likelihood W.copies (collar j) x σ) F -
      weightedMean ν (fun σ => X σ * Instrument.likelihood V.copies (collar j) x σ) F| ≤
      expense C m * charge 1 t * δ := by
  rw [mul_right_comm (expense C m)]
  refine (compare_records (K := fun _ => W) (L := fun _ => V) (a := fun z => min (loss 1 z) t)
    h hr hc hm hm' hx hf x (Finset.Subset.refl (collar j)) (fun _ hi hn => (hn hi).elim)
    (hd.mono_right (region_mono D (collar_subset j))) (collar_away D j).symm
    (fun _ _ => hl) (fun z _ => le_min (loss_nonneg _ z) ht) ?_).trans
    (mul_le_mul_of_nonneg_left
      ((charge_summable (by decide : 0 < 1) ht).sum_le_tsum _
        (fun z _ => le_min (loss_nonneg _ z) ht)) (mul_nonneg (expense_nonneg hc _) hδ))
  exact fun z hz K G hg hg' => le_min
    (contrast_collar K x hx hd hf hu hz G hg hg') (hb z hz K G hg hg')

theorem coarse_small (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2) (hs : Small ν D ρ ε) (he : 0 ≤ ε)
    (hx : Positive T X) (hd : Disjoint T (region D (box j)))
    (hf : SpinLocal (cell D 0) F) (hu : ∀ σ, |F σ| ≤ 1) (hi : SpinLocal (inner D 0 ρ) F)
    {W V : Allowed P D} (hδ : 0 ≤ δ) (hl : Restart.LetterClose W V δ)
    (x : Site → P.menu.A) :
    |weightedMean ν (fun σ => X σ * Instrument.likelihood W.copies (collar j) x σ) F -
      weightedMean ν (fun σ => X σ * Instrument.likelihood V.copies (collar j) x σ) F| ≤
      expense C m * charge 1 (3*(ε+ε)) * δ := by
  refine coarse h hr hc hm hm' (by positivity) hx hd hf hu hδ hl x ?_
  intro z hz K
  exact hs.contrast he hi (hx.product (record_positive K x ((collar j).erase z)))
    (Finset.disjoint_union_left.mpr ⟨hd.mono_right (region_cell D (zero_mem j)),
      (collar_away D j).mono_left (region_mono D (Finset.erase_subset _ _))⟩)
    (cell_disjoint D (Finset.mem_erase.mp hz).1) hu

end UniqueCFT.Report.Gauge
end
