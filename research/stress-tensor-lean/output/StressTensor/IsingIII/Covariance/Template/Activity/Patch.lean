module

public import StressTensor.IsingIII.Covariance.Template.Activity.Locality
public import StressTensor.IsingIII.Covariance.Template.Activity.Gap
import Mathlib.Tactic.Linarith

/-! Fill a block with a prescribed local pattern. A flip at its center
has the same effect on every translated stencil as in the original pattern. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Activity

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.Fluctuation (toggle)

variable {ν : CriticalState} {B : SpinConfiguration → Site → Tensor}
    {r : ℕ} {H : Point 2 → Tensor} {a : ℝ}

private theorem fill (R : ℕ) (p : Site) (σ τ : SpinConfiguration) :
    ∃ S : Finset Site, Block.inside R p S ∧ ∀ y ∈ box R, toggle S τ (y + p) = σ y := by
  let D := (box R).map (Equiv.addRight p).toEmbedding
  let S := D.filter fun z => τ z ≠ σ (z - p)
  refine ⟨S, ?_, ?_⟩
  · intro x hx i
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hx).1
    change |y i + p i - p i| ≤ (R : ℤ)
    rw [add_sub_cancel_right]
    exact mem_box.mp hy i
  · intro y hy
    have hz : y + p ∈ D := Finset.mem_map.mpr ⟨y, hy, rfl⟩
    simp only [toggle, S, Finset.mem_filter, hz, true_and, add_sub_cancel_right]
    cases τ (y + p) <;> cases σ y <;> decide

private theorem flip_center {R : ℕ} {p : Site} {S : Finset Site} (hS : Block.inside R p S)
    (τ : SpinConfiguration) :
    ∃ U : Finset Site, Block.inside R p U ∧ toggle U τ = toggle {p} (toggle S τ) := by
  by_cases hp : p ∈ S
  · refine ⟨S.erase p, fun x hx => hS x (Finset.erase_subset p S hx), ?_⟩
    funext x
    by_cases h : x = p
    · subst x
      simp [toggle, hp]
    simp [toggle, h]
  · refine ⟨insert p S, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · intro i
        simp
      exact hS x hx
    funext x
    by_cases h : x = p
    · subst x
      simp [toggle, hp]
    simp [toggle, h]

private theorem copy (hB : IsFixed ν B r) {p x : Site} {σ τ : SpinConfiguration}
    (h : ∀ y ∈ box (2 * r), τ (y + p) = σ y) (hx : x ∈ box r) :
    B τ (x + p) = B σ x := by
  rw [hB.translate]
  refine hB.locality _ _ _ fun y hy => h _ (mem_box.mpr fun i => ?_)
  rw [Pi.add_apply]
  refine (abs_add_le _ _).trans ((add_le_add (mem_box.mp hy i) (mem_box.mp hx i)).trans ?_)
  omega

private theorem physical_add (a : ℝ) (x p : Site) :
    latticePoint a (x + p) = latticePoint a x + latticePoint a p := by
  funext i
  change a * ((x i + p i : ℤ) : ℝ) = a * (x i : ℝ) + a * (p i : ℝ)
  rw [Int.cast_add, mul_add]

/-- A single flip only changes anchors at distance at most r.
Every spin used by such an anchor is copied within distance 2r. -/
theorem gap_eq (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H)
    {p : Site} {σ τ : SpinConfiguration} (h : ∀ y ∈ box (2 * r), τ (y + p) = σ y) :
    templateSum B H a τ - templateSum B H a (toggle {p} τ) =
      gap B r H σ (a, latticePoint a p) := by
  have h' (y : Site) (hy : y ∈ box (2 * r)) :
      toggle {p} τ (y + p) = toggle {0} σ y := by
    simp [toggle, h y hy]
  obtain ⟨D, hD⟩ := Agreement.finite_tensor ha hH
  let A := (box r).map (Equiv.addRight p).toEmbedding
  have hu : ∀ x ∉ D ∪ A, H (latticePoint a x) = 0 :=
    fun x hx => hD x (fun h' => hx (Finset.mem_union_left _ h'))
  rw [Upper.templateSum_eq_sum B hu, Upper.templateSum_eq_sum B hu, ← Finset.sum_sub_distrib]
  refine (Finset.sum_subset (Finset.subset_union_right : A ⊆ D ∪ A) ?_).symm.trans ?_
  · intro x _ hx
    have hm : ∀ y ∈ box r, y + x ∉ ({p} : Finset Site) := by
      intro y hy he
      apply hx
      refine Finset.mem_map.mpr ⟨-y, mem_box.mpr ?_, ?_⟩
      · intro i
        rw [Pi.neg_apply, abs_neg]
        exact mem_box.mp hy i
      change -y + p = x
      rw [← Finset.mem_singleton.mp he, neg_add_cancel_left]
    rw [unchanged hB hm τ, sub_self]
  · rw [Finset.sum_map, gap]
    refine Finset.sum_congr rfl fun x hx => ?_
    simp only [show (Equiv.addRight p).toEmbedding x = x + p from rfl,
      copy hB h hx, copy hB h' hx, physical_add]

/-- For every exterior configuration at least one of the two fillings
gives a change of at least half the absolute gap. -/
theorem active_of_gap (hB : IsFixed ν B r) (ha : 0 < a) (hH : IsTensorTest H)
    (σ : SpinConfiguration) {d : ℝ} {p : Site}
    (hg : 2 * d ≤ |gap B r H σ (a, latticePoint a p)|) :
    Block.Active (2 * r) (templateSum B H a) d p := by
  intro τ
  obtain ⟨S, hS, he⟩ := fill (2 * r) p σ τ
  obtain ⟨U, hU, hu⟩ := flip_center hS τ
  rw [← gap_eq hB ha hH he, ← hu] at hg
  have h := hg.trans (abs_sub_le _ (templateSum B H a τ) _)
  rw [abs_sub_comm _ (templateSum B H a τ)] at h
  by_cases hs : d ≤ |templateSum B H a τ - templateSum B H a (toggle S τ)|
  · exact ⟨S, hS, hs⟩
  exact ⟨U, hU, by linarith only [hs, h]⟩

end StressTensor.IsingIII.Covariance.Template.Activity
end
