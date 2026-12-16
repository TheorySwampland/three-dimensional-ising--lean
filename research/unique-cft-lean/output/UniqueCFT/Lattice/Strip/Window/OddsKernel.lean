module

public import UniqueCFT.Lattice.Strip.Window.Odds

/-! The ordinary two-record density as the likelihood ratio with no
initial pins. Reading a sample on the plane and embedding the two
finite sets in the bulk give exactly the same density. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Likelihood

open Entropy MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

theorem ratio_empty {ι : Type*} [DecidableEq ι] (ν : ProbabilityMeasure (ι → Bool))
    (A B : Finset ι) (x : ι → Bool) :
    ratio ν A ∅ B x = kernel ν A B x := by
  have he : mass ν ∅ x = 1 := by
    rw [mass, Entropy.weight, Entropy.cylinder_empty, probReal_univ]
  simp only [ratio_eq, kernel_eq, he, Finset.empty_union, Finset.union_empty, mul_one]

theorem mass_planeRead (ν : CriticalState) (A : Finset PlaneSite) (σ : SpinConfiguration) :
    mass (planeLaw ν) A (planeRead σ) = mass ν.val (A.image planeEmbed) σ := by
  unfold mass Entropy.weight
  rw [planeLaw_apply ν (measurableSet_cylinder _)]
  congr 1
  ext ω
  simp only [Set.mem_preimage, cylinder_eq, Finset.mem_image, planeRead, Function.comp_apply]
  exact ⟨fun h _ ⟨i, hi, he⟩ => he ▸ h i hi, fun h i hi => h _ ⟨i, hi, rfl⟩⟩

theorem kernel_planeRead (ν : CriticalState) (A B : Finset PlaneSite) (σ : SpinConfiguration) :
    kernel (planeLaw ν) A B (planeRead σ) =
      kernel ν.val (A.image planeEmbed) (B.image planeEmbed) σ := by
  simp only [kernel_eq, mass_planeRead, Finset.image_union]

theorem ratio_planeRead (ν : CriticalState) (S E F : Finset PlaneSite) (σ : SpinConfiguration) :
    ratio (planeLaw ν) S E F (planeRead σ) =
      ratio ν.val (S.image planeEmbed) (E.image planeEmbed) (F.image planeEmbed) σ := by
  simp only [ratio_eq, mass_planeRead, Finset.image_union]

variable {A : Set ℂ} {D : ℝ}

/-- Uniform bounds in either direction on a planar two-record density. -/
theorem exists_kernel_bound (ν : CriticalState) (hA : Bornology.IsBounded A) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {a : ℝ} {ω : Circle × ℂ} {S F : Finset PlaneSite}, 0 < a → a ≤ η →
        (∀ i ∈ S, a • Sweep.position ω i ∈ A) →
        (∀ i ∈ S, ∀ j ∈ F, D ≤ a * (latticeRadius (planeEmbed j - planeEmbed i) : ℝ)) →
        ∀ x, 1 ≤ C * kernel (planeLaw ν) S F x ∧ kernel (planeLaw ν) S F x ≤ C := by
  obtain ⟨η, C, hη, hC, h⟩ := exists_ratio_bound ν hA hD
  refine ⟨η, C, hη, hC, ?_⟩
  intro a ω S F ha hmesh hs hf x
  rw [← ratio_empty]
  exact h ha hmesh hs hf x

theorem exists_kernel_distance (ν : CriticalState) (hA : Bornology.IsBounded A) (hD : 0 < D) :
    ∃ η C : ℝ, 0 < η ∧ 1 ≤ C ∧
      ∀ {a : ℝ} {ω : Circle × ℂ} {S F : Finset PlaneSite}, 0 < a → a ≤ η →
        (∀ i ∈ S, a • Sweep.position ω i ∈ A) →
        (∀ i ∈ S, ∀ j ∈ F, D ≤ dist (a • Sweep.position ω j) (a • Sweep.position ω i)) →
        ∀ x, 1 ≤ C * kernel (planeLaw ν) S F x ∧ kernel (planeLaw ν) S F x ≤ C := by
  obtain ⟨η, C, hη, hC, h⟩ := exists_ratio_distance ν hA hD
  refine ⟨η, C, hη, hC, ?_⟩
  intro a ω S F ha hmesh hs hf x
  rw [← ratio_empty]
  exact h ha hmesh hs hf x

end UniqueCFT.StripWindow.Likelihood
end
