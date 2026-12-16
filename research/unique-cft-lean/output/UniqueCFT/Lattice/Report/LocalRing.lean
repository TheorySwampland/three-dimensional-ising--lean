module

public import UniqueCFT.Lattice.Report.Centered
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Factor a posterior on an arbitrary finite cell set into a central
box, its complete distance-two ring, and everything else. All weights
outside the ring may change between the two posterior laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Mixing QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open scoped Classical

variable {ν : CriticalState} {D : ℕ} {a r ε η : ℝ} {z j : Site} {n : ℕ}
    {J C : Finset Site} {f X Y : SpinConfiguration → ℝ}
    {K : Site → SpinConfiguration → ℝ}

def around (z : Site) (n : ℕ) : Finset Site := (box n).image (fun i => z+i)

theorem mem_around : j ∈ around z n ↔ latticeRadius (j-z) ≤ n := by
  rw [around, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using mem_box_iff_latticeRadius_le.mp hi
  · intro h
    exact ⟨j-z, mem_box_iff_latticeRadius_le.mpr h, by abel⟩

theorem around_factors (K : Site → SpinConfiguration → ℝ) (z : Site) (σ : SpinConfiguration) :
    factors (around z 2) K σ =
      factors (around z 1) K σ * factors ring (fun j => K (z+j)) σ := by
  have hs : around z 1 ⊆ around z 2 :=
    fun _ hi => mem_around.mpr ((mem_around.mp hi).trans (by decide))
  have hd : around z 2 \ around z 1 = ring.image (fun i => z+i) := by
    ext j
    rw [Finset.mem_sdiff, mem_around, mem_around, Finset.mem_image]
    constructor
    · intro h
      exact ⟨j-z, mem_ring.mpr (by omega), by abel⟩
    · rintro ⟨i, hi, rfl⟩
      have h := mem_ring.mp hi
      simp [h]
  unfold factors
  rw [← Finset.prod_sdiff hs, hd, Finset.prod_image (fun _ _ _ _ he => add_left_cancel he), mul_comm]

theorem split_factors (hz : safe J z 2) (X : SpinConfiguration → ℝ)
    (K : Site → SpinConfiguration → ℝ) :
    (fun σ => X σ * factors J K σ) = fun σ =>
      factors (around z 1) K σ * (X σ * factors (J \ around z 2) K σ) *
        factors ring (fun j => K (z+j)) σ := by
  have hs : around z 2 ⊆ J := fun i hi => hz i (mem_around.mp hi)
  have he (σ) : factors (J \ around z 2) K σ * factors (around z 2) K σ =
      factors J K σ := Finset.prod_sdiff hs
  funext σ
  rw [← he, around_factors]
  ring

private theorem around_cell (z : Site) (n D : ℕ) :
    ∀ i ∈ (around z n).biUnion (cell D), ∃ j ∈ box n, i ∈ cell D (z+j) := by
  intro i hi
  simp only [around, Finset.mem_biUnion, Finset.mem_image] at hi
  obtain ⟨_, ⟨j, hj, rfl⟩, hx⟩ := hi
  exact ⟨j, hj, hx⟩

private theorem outside_cell (hc : ∀ i ∈ C, i ∉ J.biUnion (cell D)) (hs : around z n ⊆ J) :
    ∀ i ∈ C ∪ (J \ around z n).biUnion (cell D), ∀ j ∈ box n, i ∉ cell D (z+j) := by
  intro i hmem j hj he
  have ht : z+j ∈ around z n := Finset.mem_image_of_mem (fun i => z+i) hj
  rcases Finset.mem_union.mp hmem with hC | hJ
  · exact hc _ hC (Finset.mem_biUnion.mpr ⟨_, hs ht, he⟩)
  rw [Finset.mem_biUnion] at hJ
  obtain ⟨w, hw, hw'⟩ := hJ
  exact (Finset.mem_sdiff.mp hw).2 ((cell_unique he hw') ▸ ht)

private theorem target_in (z : Site) (n D : ℕ) :
    cell D z ⊆ (around z n).biUnion (cell D) := by
  have hm : z ∈ around z n := mem_around.mpr (by
    rw [sub_self, ConstructiveQFT.Model.Ising3D.ScalingLimit.latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _)
  intro x hx
  rw [Finset.mem_biUnion]
  exact ⟨z, hm, hx⟩

set_option maxHeartbeats 800000 in
theorem ScreensRing.local_test (h : ScreensRing ν a r D ε η)
    (hz : safe J z 2)
    (hk : ∀ j ∈ ring, CellFactor ν a r D (z+j) (K (z+j)) ε)
    (hl : ∀ i ∈ J, SpinLocal (cell D i) (K i)) (hn : ∀ i ∈ J, ∀ σ, 0 ≤ K i σ)
    (hc : ∀ i ∈ C, i ∉ J.biUnion (cell D))
    (lx : SpinLocal C X) (ly : SpinLocal C Y)
    (hx : ∀ σ, 0 ≤ X σ) (hy : ∀ σ, 0 ≤ Y σ)
    (hx' : 0 < ∫ σ, X σ * factors J K σ ∂ν.val.toMeasure)
    (hy' : 0 < ∫ σ, Y σ * factors J K σ ∂ν.val.toMeasure)
    (lf : SpinLocal (cell D z) f) (hf : ∀ σ, |f σ| ≤ 1) :
    |weightedMean ν (fun σ => X σ * factors J K σ) f -
      weightedMean ν (fun σ => Y σ * factors J K σ) f| ≤ η := by
  have hi : around z 1 ⊆ J := fun i h => hz i ((mem_around.mp h).trans (by decide))
  have hb := around_cell z 1 D
  have ho := outside_cell (z := z) (n := 2) hc (fun i h => hz i (mem_around.mp h))
  have hs := target_in z 1 D
  have hl₀ := factors_local (K := K) (S := cell D) (I := around z 1) (fun i h => hl i (hi h))
  have hl₁ := factors_local (K := K) (S := cell D) (I := J \ around z 2)
    (fun i h => hl i (Finset.sdiff_subset h))
  have hn₁ := factors_nonneg (K := K) (I := J \ around z 2) (fun i h => hn i (Finset.sdiff_subset h))
  have hn₀ := factors_nonneg (K := K) (I := around z 1) (fun i h => hn i (hi h))
  let prob := fun L : SpinConfiguration → ℝ => ∫ σ, L σ ∂ν.val.toMeasure
  have ex := split_factors hz X K
  have ey := split_factors hz Y K
  have hp := hx'.trans_eq (congrArg prob ex)
  have hq := hy'.trans_eq (congrArg prob ey)
  have ht := h.centered (z := z) (K := fun j => K (z+j)) (p := factors (around z 1) K)
    (B := (around z 1).biUnion (cell D)) (C := C ∪ (J \ around z 2).biUnion (cell D))
    (X := fun σ => X σ * factors (J \ around z 2) K σ)
    (Y := fun σ => Y σ * factors (J \ around z 2) K σ)
    hk hb ho hl₀ (lf.mono hs) (lx.product hl₁) (ly.product hl₁)
    hn₀ hf (fun σ => mul_nonneg (hx σ) (hn₁ σ)) (fun σ => mul_nonneg (hy σ) (hn₁ σ)) hp hq
  rw [ex, ey]
  exact ht

end UniqueCFT.Report
end
