module

public import UniqueCFT.Lattice.Strip.Window.OddsTable
public import UniqueCFT.Lattice.ExternalField.Separated
public import UniqueCFT.Lattice.ExternalField.Conditioning
public import UniqueCFT.Lattice.PlaneBlock
public import UniqueCFT.Lattice.PlaneSupport

/-! Separated records of the infinite critical plane, with an arbitrary
finite record held fixed. The comparison constant comes from the finite
three-dimensional model in arbitrary external fields. In particular it
is independent of the sizes and locations of the pinned records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy Filter MeasureTheory Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {S E F : Finset PlaneSite} {n : ℕ} {C : ℝ}

/-- The denominator of a free-box table is common to all entries.
Strong fields on E can therefore realize any additional conditioning
without changing the comparison constant. -/
theorem odds_planeBox (hS : S ⊆ planeBox n) (hE : E ⊆ planeBox n) (hF : F ⊆ planeBox n)
    (z : Pattern E)
    (h : ∀ g, CrossRatioBound (blockWeight
      (IsingI.Harnack.coupling (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.graph (box n)))
      g (planeBlock hS) (planeBlock hF)) C) :
    CrossRatioBound (pinnedTable (planeBoxLaw n) S F z) C := by
  have ht := crossRatioBound_pinnedBlockWeight _ 0 (planeBlock hS) (planeBlock hF)
    (planeBlock hE) (planeBlockPattern hE z) h
  intro x x' y y'
  simp only [planeBoxLaw_pinnedTable hS hF hE]
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (ht (planeBlockPattern hS x) (planeBlockPattern hS x')
      (planeBlockPattern hF y) (planeBlockPattern hF y')) (mul_self_nonneg _)

/-- A uniform two-block comparison in every finite box gives the
corresponding comparison of infinite-plane tables. The third block can
contain sites of either measured block. -/
theorem exists_pinned_odds (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ S F : Finset PlaneSite,
      (∀ i ∈ S, latticeRadius (planeEmbed i - o) ≤ k * R) →
      (∀ i ∈ S, ∀ j ∈ F, R ≤ latticeRadius (planeEmbed j - planeEmbed i)) →
      ∀ {E : Finset PlaneSite} (z : Pattern E),
        CrossRatioBound (pinnedTable (planeLaw ν) S F z) C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR S F hs hf E z
  apply CrossRatioBound.of_tendsto (P := fun n => pinnedTable (planeBoxLaw n) S F z)
    (l := atTop) (tendsto_table (planeBoxLaw_converges ν) z)
  filter_upwards [tendsto_planeBox.eventually (eventually_ge_atTop S),
    tendsto_planeBox.eventually (eventually_ge_atTop E),
    tendsto_planeBox.eventually (eventually_ge_atTop F)] with n hS hE hF
  apply odds_planeBox hS hE hF z
  apply h (box n) o R hR
  · intro i hi
    obtain ⟨u, hu⟩ := (mem_planeBlock_iff hS i).mp hi
    rw [← hu]
    exact hs _ u.prop
  · intro i hi j hj
    obtain ⟨u, hu⟩ := (mem_planeBlock_iff hS i).mp hi
    obtain ⟨v, hv⟩ := (mem_planeBlock_iff hF j).mp hj
    rw [← hu, ← hv]
    exact hf _ u.prop _ v.prop

/-- Conditional likelihoods at a fixed bound on the aspect ratio. -/
theorem exists_ratio_lattice (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ S F : Finset PlaneSite,
      (∀ i ∈ S, latticeRadius (planeEmbed i - o) ≤ k * R) →
      (∀ i ∈ S, ∀ j ∈ F, R ≤ latticeRadius (planeEmbed j - planeEmbed i)) →
      ∀ E x, 1 ≤ C * ratio (planeLaw ν) S E F x ∧ ratio (planeLaw ν) S E F x ≤ C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_pinned_odds ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR S F hs hf E x
  exact ratio_of_table (fun _ => planeLaw_weight_pos ν _) x (h o R hR S F hs hf _)

end UniqueCFT.StripWindow.Likelihood
end
