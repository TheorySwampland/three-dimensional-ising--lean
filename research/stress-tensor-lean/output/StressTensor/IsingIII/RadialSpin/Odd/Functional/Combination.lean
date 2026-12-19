module

public import StressTensor.IsingIII.RadialSpin.Odd.Functional.Main
import Mathlib.Tactic.Linarith

/-! Rotation and dilation pairings on the full ambient space, with the
locality bounds needed for point tests and for unit sphere records. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {J : Field μ} {χ : RealTest} {F G : Ambient μ}

def rotationMap (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (i j : Fin 3) :
    Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ :=
  momentMap hμ hs hJ s hχ (continuous_apply i) j -
    momentMap hμ hs hJ s hχ (continuous_apply j) i

theorem rotationMap_apply (hJ : ∀ i j, Mode hs d (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (i j : Fin 3) (F G : Ambient μ) :
    rotationMap hμ hs hJ s hχ i j F G = rotation hμ hs d J s χ F G i j := rfl

def dilationMap (hJ : ∀ i j, Mode hs 3 (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) : Ambient μ →L[ℝ] Ambient μ →L[ℝ] ℝ :=
  ∑ j, momentMap hμ hs hJ s hχ (continuous_apply j) j

theorem dilationMap_apply (hJ : ∀ i j, Mode hs 3 (J i j)) (s : ℝ)
    (hχ : HasCompactSupport ⇑χ) (F G : Ambient μ) :
    dilationMap hμ hs hJ s hχ F G = dilation hμ hs J s χ F G := by
  simp only [dilationMap, sum_apply, momentMap_apply, dilation]

theorem rotation_cutoff_left (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (i j : Fin 3)
    (hG : G ∈ localSpace μ (outside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside (1/16))ᶜ, ⟪Y, X⟫ = 0) :
    rotation hμ hs d J s χ X G i j = 0 := by
  rw [rotation, moment_cutoff_left hμ hs hJ hs' hb hχ _ _ hG X hX,
    moment_cutoff_left hμ hs hJ hs' hb hχ _ _ hG X hX, sub_self]

theorem rotation_cutoff_right (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (i j : Fin 3)
    (hF : F ∈ localSpace μ (inside (1/16))) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (outside 1)ᶜ, ⟪Y, X⟫ = 0) :
    rotation hμ hs d J s χ F X i j = 0 := by
  rw [rotation, moment_cutoff_right hμ hs hJ hs' hb hχ _ _ hF X hX,
    moment_cutoff_right hμ hs hJ hs' hb hχ _ _ hF X hX, sub_self]

theorem dilation_cutoff_left (hJ : ∀ i j, Mode hs 3 (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ)
    (hG : G ∈ localSpace μ (outside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside (1/16))ᶜ, ⟪Y, X⟫ = 0) :
    dilation hμ hs J s χ X G = 0 := by
  unfold dilation
  exact Finset.sum_eq_zero fun _ _ => moment_cutoff_left hμ hs hJ hs' hb hχ _ _ hG X hX

theorem dilation_cutoff_right (hJ : ∀ i j, Mode hs 3 (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ)
    (hF : F ∈ localSpace μ (inside (1/16))) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (outside 1)ᶜ, ⟪Y, X⟫ = 0) :
    dilation hμ hs J s χ F X = 0 := by
  unfold dilation
  exact Finset.sum_eq_zero fun _ _ => moment_cutoff_right hμ hs hJ hs' hb hχ _ _ hF X hX

/-- Recording on the unit sphere uses locality in the open unit ball,
so the test can be any reading in that ball. -/
theorem moment_inside_right (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (w : Point 2 → ℝ) (j : Fin 3)
    (hF : F ∈ localSpace μ (inside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside 1), ⟪Y, X⟫ = 0) :
    moment hμ hs d J s χ F X w j = 0 := by
  unfold moment
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hx : x ∈ tsupport ⇑(partialTest i χ)
  · have hi : insideAt x s ⊆ inside 1 := by
      refine (insideAt_contained x s).trans fun y hy => ?_
      change radius y < s + radius x at hy
      change radius y < 1
      linarith only [hy, hb, (hχ.support i hx).2]
    have hl := localSpace_mono μ hi (insert_inside hμ hs d (J i j) x hs')
    rw [bind_local_right (insert_bounded hμ hs (hJ i j) x s) hl hF hX, zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero]

theorem rotation_inside_right (hJ : ∀ i j, Mode hs d (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ) (i j : Fin 3)
    (hF : F ∈ localSpace μ (inside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside 1), ⟪Y, X⟫ = 0) :
    rotation hμ hs d J s χ F X i j = 0 := by
  rw [rotation, moment_inside_right hμ hs hJ hs' hb hχ _ _ hF X hX,
    moment_inside_right hμ hs hJ hs' hb hχ _ _ hF X hX, sub_self]

theorem dilation_inside_right (hJ : ∀ i j, Mode hs 3 (J i j)) (hs' : 0 < s)
    (hb : s ≤ 1/1024) (hχ : Cutoff χ)
    (hF : F ∈ localSpace μ (inside 1)) (X : Ambient μ)
    (hX : ∀ Y ∈ localSpace μ (inside 1), ⟪Y, X⟫ = 0) :
    dilation hμ hs J s χ F X = 0 := by
  unfold dilation
  exact Finset.sum_eq_zero fun _ _ => moment_inside_right hμ hs hJ hs' hb hχ _ _ hF X hX

end StressTensor.IsingIII.RadialSpin.Odd
end
