module

public import UniqueCFT.Lattice.Report.PinStep
public import UniqueCFT.Lattice.Report.Reach
import IsingI.Harnack.Cut

/-! The exploration keeps a finite region of agreement J, and a finite
set F of cells not yet fixed. Every unrevealed cell away from the test
region carries an admissible outcome. Revealing one cell removes it from
F in both branches and removes it from J only on disagreement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Reach

open MeasureTheory Mixing QFTModel.Ising3D Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open IsingI.Harnack (radius_triangle radius_symm)
open Entropy (Pattern)
open Collar (pin pin_local pin_nonneg)
open scoped Classical

variable {ν : CriticalState} {a r ε : ℝ} {D k : ℕ} {z : Site}
    {J F C : Finset Site} {K : Site → SpinConfiguration → ℝ}

/-- No observation is needed in the target region itself. -/
structure Ready (ν : CriticalState) (a r : ℝ) (D k : ℕ) (ε : ℝ)
    (J F : Finset Site) (K : Site → SpinConfiguration → ℝ) : Prop where
  localAt : ∀ z ∈ J, SpinLocal (cell D z) (K z)
  nonneg : ∀ z ∈ J, ∀ σ, 0 ≤ K z σ
  screen : ∀ z ∈ J, z ∉ box k → CellFactor ν a r D z (K z) ε
  fixed : ∀ z ∈ J, z ∉ F → ∃ w : Pattern (cell D z), K z = pin w

theorem Ready.initial
    (hl : ∀ z ∈ J, SpinLocal (cell D z) (K z))
    (hn : ∀ z ∈ J, ∀ σ, 0 ≤ K z σ)
    (hs : ∀ z ∈ J, z ∉ box k → CellFactor ν a r D z (K z) ε) :
    Ready ν a r D k ε J J K :=
  ⟨hl, hn, hs, fun _ h h' => (h' h).elim⟩

theorem Ready.lose (h : Ready ν a r D k ε J F K) (z : Site) :
    Ready ν a r D k ε (J.erase z) (F.erase z) K := by
  refine ⟨fun i hi => h.localAt i (Finset.mem_of_mem_erase hi),
    fun i hi => h.nonneg i (Finset.mem_of_mem_erase hi),
    fun i hi => h.screen i (Finset.mem_of_mem_erase hi), ?_⟩
  intro i hi hn
  obtain ⟨hne, hi⟩ := Finset.mem_erase.mp hi
  exact h.fixed i hi fun hi' => hn (Finset.mem_erase.mpr ⟨hne, hi'⟩)

theorem Ready.resolve (h : Ready ν a r D k ε J F K)
    (ha : 0 < a) (hd : a * (D : ℝ) = 1) (hr : 0 < r) (hr' : r < 1/2)
    (he : 0 ≤ ε) (w : Pattern (cell D z)) :
    Ready ν a r D k ε J (F.erase z) (fixCell K z w) := by
  constructor
  · intro i hi
    by_cases h₀ : i = z
    · subst i
      simpa only [fixCell, Function.update_self] using pin_local w
    rw [fixCell, Function.update_of_ne h₀]
    exact h.localAt i hi
  · intro i hi
    by_cases h₀ : i = z
    · subst i
      simpa only [fixCell, Function.update_self] using pin_nonneg w
    rw [fixCell, Function.update_of_ne h₀]
    exact h.nonneg i hi
  · intro i hi hi'
    by_cases h₀ : i = z
    · subst i
      rw [fixCell, Function.update_self]
      exact cellFactor_pin ν ha hd hr hr' he z w
    rw [fixCell, Function.update_of_ne h₀]
    exact h.screen i hi hi'
  · intro i hi hn
    by_cases h₀ : i = z
    · subst i
      exact ⟨w, Function.update_self _ _ _⟩
    rw [fixCell, Function.update_of_ne h₀]
    exact h.fixed i hi fun h' => hn (Finset.mem_erase.mpr ⟨h₀,h'⟩)

theorem outside_erase (hc : ∀ i ∈ C, i ∉ J.biUnion (cell D)) (z : Site) :
    ∀ i ∈ C ∪ cell D z, i ∉ (J.erase z).biUnion (cell D) := by
  intro i hi h
  obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp h
  rcases Finset.mem_union.mp hi with hi | hi
  · exact hc _ hi (Finset.mem_biUnion.mpr ⟨j, Finset.mem_of_mem_erase hj, hij⟩)
  · exact (Finset.mem_erase.mp hj).1 (cell_unique hij hi)

theorem safe_target (h : box (k+5) ⊆ J) (hz : latticeRadius z ≤ k+2) : safe J z 3 := by
  intro i hi
  have ht := radius_triangle i z 0
  rw [sub_zero, sub_zero] at ht
  exact h (mem_box_iff_latticeRadius_le.mpr (by omega))

theorem target_deep (h : box (k+5) ⊆ J) (D : ℕ) :
    (box k).biUnion (cell D) ⊆ (deep J).biUnion (cell D) := by
  intro i hi
  obtain ⟨z, hz, hx⟩ := Finset.mem_biUnion.mp hi
  have hs := safe_target (z := z) h
    ((mem_box_iff_latticeRadius_le.mp hz).trans (by omega))
  exact Finset.mem_biUnion.mpr ⟨z, mem_deep.mpr ⟨hs.mem, hs⟩, hx⟩

theorem Ready.ring (h : Ready ν a r D k ε J F K) (hh : box (k+5) ⊆ J) (hz : z ∈ wall J) :
    ∀ j ∈ Seam.ring, CellFactor ν a r D (z+j) (K (z+j)) ε := by
  intro j hj
  have hj' : latticeRadius (z+j-z) ≤ 2 := by simpa using (mem_ring.mp hj).le
  obtain ⟨_, hs, hn⟩ := mem_wall.mp hz
  apply h.screen _ (hs _ hj')
  intro ht
  have hx := radius_triangle z (z+j) 0
  rw [sub_zero, sub_zero, radius_symm z (z+j)] at hx
  have := mem_box_iff_latticeRadius_le.mp ht
  exact hn (safe_target hh (by omega))

end UniqueCFT.Report.Reach
end
