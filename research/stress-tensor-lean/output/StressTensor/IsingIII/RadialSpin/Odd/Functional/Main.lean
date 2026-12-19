module

public import StressTensor.IsingIII.RadialSpin.Odd.Functional.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
import Mathlib.Tactic.Linarith

/-! Locality of the moment in each test, including the fixed annulus
between the two test regions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {χ : RealTest} {F G : Ambient μ} {U V : Set (Point 2)}

/-- The other test and the insertion are both local to the complement
of the left test region. No bound on the right test is needed. -/
theorem moment_local_left (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hUV : Disjoint U V)
    (hsep : ∀ i, ∀ x ∈ tsupport ⇑(partialTest i χ), insideAt x s ⊆ Uᶜ ∩ Vᶜ)
    (w : Point 2 → ℝ) (j : Fin 3) (hG : G ∈ localSpace μ V) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ Uᶜ, ⟪Y, X⟫ = 0) :
    moment hμ hs d J s χ X G w j = 0 := by
  have hg : G ∈ localSpace μ Uᶜ :=
    localSpace_mono μ (show V ⊆ Uᶜ from Set.disjoint_right.mp hUV) hG
  unfold moment
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hx : x ∈ tsupport ⇑(partialTest i χ)
  · have hi : insideAt x s ⊆ Uᶜ := fun _ hy => (hsep i x hx hy).1
    have hl := localSpace_mono μ hi (insert_inside hμ hs d (J i j) x hs')
    rw [bind_local_left (insert_bounded hμ hs (hJ i j) x s) hl hg hX, zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem moment_local_right (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hUV : Disjoint U V)
    (hsep : ∀ i, ∀ x ∈ tsupport ⇑(partialTest i χ), insideAt x s ⊆ Uᶜ ∩ Vᶜ)
    (w : Point 2 → ℝ) (j : Fin 3) (hF : F ∈ localSpace μ U) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ Vᶜ, ⟪Y, X⟫ = 0) :
    moment hμ hs d J s χ F X w j = 0 := by
  rw [moment_swap hμ hs hJ]
  exact moment_local_left hμ hs hJ hs' hUV.symm
    (fun i x hx _ hy => ⟨(hsep i x hx hy).2, (hsep i x hx hy).1⟩) w j hF X hX

theorem moment_regions_disjoint : Disjoint (inside (1/16)) (outside 1) := by
  refine Set.disjoint_left.mpr fun x hx ho => ?_
  change radius x < 1/16 at hx
  change 1 < radius x at ho
  linarith only [hx, ho]

theorem Cutoff.test_separation (hχ : Cutoff χ) (hb : s ≤ 1/1024) (i : Fin 3)
    (x : Point 2) (hx : x ∈ tsupport ⇑(partialTest i χ)) :
    insideAt x s ⊆ (inside (1/16))ᶜ ∩ (outside 1)ᶜ := by
  obtain ⟨hl, hr⟩ := hχ.support i hx
  intro y hy
  change radius (y-x) < s at hy
  have h₁ := radius_triangle x y 0
  have h₂ := radius_triangle y x 0
  rw [sub_zero, sub_zero, radius_sub x y] at h₁
  rw [sub_zero, sub_zero] at h₂
  change ¬radius y < 1/16 ∧ ¬1 < radius y
  constructor
  · linarith only [hl, h₁, hy, hb]
  · linarith only [hr, h₂, hy, hb]

theorem moment_cutoff_left (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (w : Point 2 → ℝ) (j : Fin 3)
    (hG : G ∈ localSpace μ (outside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside (1/16))ᶜ, ⟪Y, X⟫ = 0) :
    moment hμ hs d J s χ X G w j = 0 :=
  moment_local_left hμ hs hJ hs' moment_regions_disjoint (hχ.test_separation hb) w j hG X hX

theorem moment_cutoff_right (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (w : Point 2 → ℝ) (j : Fin 3)
    (hF : F ∈ localSpace μ (inside (1/16))) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (outside 1)ᶜ, ⟪Y, X⟫ = 0) :
    moment hμ hs d J s χ F X w j = 0 :=
  moment_local_right hμ hs hJ hs' moment_regions_disjoint (hχ.test_separation hb) w j hF X hX

end StressTensor.IsingIII.RadialSpin.Odd
end
