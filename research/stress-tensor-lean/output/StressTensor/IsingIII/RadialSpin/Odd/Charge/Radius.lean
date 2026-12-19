module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Odd.Cutoff.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Local
import UniqueCFT.Conformal.Radial.ProductRadius
import Mathlib.Tactic.Linarith

/-! Changing the current radius on the fixed annulus, and changing
the radius of the central magnetic insertion at the same time. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d r s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest}
    {F G : Ambient μ} {u : Space μ}

theorem insert_small (hs : IsScaleCovariant μ Δ) (d : ℝ) (u : Space μ)
    (hr : 0 < r) {b : ℝ} (hb : r ≤ b) :
    insertAt hμ hs d u 0 r ∈ localSpace μ (inside b) := by
  have hi := insert_inside hμ hs d u 0 hr
  rw [insideAt_zero] at hi
  exact localSpace_mono μ (show inside r ⊆ inside b from
    fun _ h => lt_of_lt_of_le h hb) hi

theorem moment_pair (hJ : ∀ i j, Mode hcf.1 d (J i j)) (hχ : Cutoff χ)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1/1024)
    (hF : F ∈ localSpace μ (inside (1/16))) (hG : G ∈ localSpace μ (outside 1))
    (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hcf.1 d J r χ F G w j = moment hμ hcf.1 d J s χ F G w j := by
  unfold moment
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ⇑(partialTest i χ)
  · obtain ⟨hl, hh⟩ := hχ.support i hx
    have hf : inside (1/16) ⊆ outsideAt x s := by
      rw [← insideAt_zero]
      apply separated_ball
      rw [sub_zero]
      linarith only [hl, hs]
    have hg : outside 1 ⊆ outsideAt x s := by
      rw [← outsideAt_zero]
      apply outsideAt_subset
      rw [sub_zero]
      linarith only [hh, hs]
    rw [bind_insert_pair hμ hcf (hJ i j) hr hrs (localSpace_mono μ hf hF)
      (localSpace_mono μ hg hG)]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero, mul_zero]

theorem rotation_pair (hJ : ∀ i j, Mode hcf.1 d (J i j)) (hχ : Cutoff χ)
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1/1024)
    (hF : F ∈ localSpace μ (inside (1/16))) (hG : G ∈ localSpace μ (outside 1))
    (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J r χ F G i j = Odd.rotation hμ hcf.1 d J s χ F G i j := by
  simp only [Odd.rotation, moment_pair hμ hcf hJ hχ hr hrs hs hF hG]

theorem moment_center_pair (hJ : ∀ i j, Mode hcf.1 d (J i j)) (hχ : Cutoff χ)
    (hu : Mode hcf.1 Δ u) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (w : Point 2 → ℝ) (j : Fin 3) :
    moment hμ hcf.1 d J r χ (insertAt hμ hcf.1 Δ u 0 r) G w j =
      moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G w j := by
  have hf := insert_small hμ hcf.1 Δ u hr (show r ≤ 1/16 by linarith only [hrs, hs])
  rw [moment_pair hμ hcf hJ hχ hr hrs hs hf hG]
  unfold moment
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  by_cases hx : x ∈ tsupport ⇑(partialTest i χ)
  · have hu' := insert_bounded hμ hcf.1 (hJ i j) x s
    have hi : insideAt x s ⊆ outsideAt 0 s := by
      apply separated_ball
      rw [radius_sub, sub_zero]
      linarith only [(hχ.support i hx).1, hs]
    have hg : outside 1 ⊆ outsideAt 0 s := by
      rw [outsideAt_zero]
      exact fun _ h => lt_trans (show s < 1 by linarith only [hs]) h
    have hU := localSpace_mono μ hi (insert_inside hμ hcf.1 d (J i j) x (hr.trans_le hrs))
    rw [bind_middle_inner hu', bind_middle_inner hu', insert_pair hμ hcf hu hr hrs
      (Joint.Probe.packet_local hu' hU (localSpace_mono μ hg hG))]
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero, mul_zero]

theorem rotation_center_pair (hJ : ∀ i j, Mode hcf.1 d (J i j)) (hχ : Cutoff χ)
    (hu : Mode hcf.1 Δ u) (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (i j : Fin 3) :
    Odd.rotation hμ hcf.1 d J r χ (insertAt hμ hcf.1 Δ u 0 r) G i j =
      Odd.rotation hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G i j := by
  simp only [Odd.rotation, moment_center_pair hμ hcf hJ hχ hu hr hrs hs hG]

end StressTensor.IsingIII.RadialSpin.Odd
end
