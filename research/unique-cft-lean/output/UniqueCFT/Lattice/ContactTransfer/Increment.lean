module

public import UniqueCFT.Lattice.ContactTransfer.Test

/-! Transfer of a fixed interior test on the left against a full finite
arm on the right. The entire central disk is retained in both lattices.
The finite-grid difference is nonnegative once the windows are disjoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition StripWindow PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A D Q : VonNeumannAlgebra H}
    {r u v y : ℝ} {P : Set ℂ} {s N : ℕ → ℝ}

theorem eventually_arm_disjoint (ha : Window P) (hi : closure P ⊆ leftArm r u)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop) :
    ∀ᶠ n in atTop, Disjoint (magnify (N n) P) (tube (N n*s n) 0 (N n*v)) := by
  have hN' := hN.eventually (eventually_gt_atTop 0)
  filter_upwards [eventually_magnify_subset_wing ha hi hs hN',hN'] with n hn hn'
  rw [mul_neg,mul_zero] at hn
  apply Set.disjoint_left.mpr
  intro z hz ht
  have ht' := (hn hz).1
  have he := Set.mem_inter ht' ht
  rw [tube_inter (neg_nonpos.mpr (mul_nonneg hn'.le hu)) (mul_nonneg hn'.le hv),
    tube_singleton, Complex.ofReal_zero] at he
  exact (hn hz).2 he

theorem diff_nonneg {S : Finset Sweep.Site → ℝ} (h : Submodular S)
    {A B C : Set ℂ} (ha : Window A) (hc : Window C) (hbc : B ⊆ C)
    (hd : Disjoint A C) (ω : Circle × ℂ) :
    0 ≤ sampleInfo S A C ω - sampleInfo S A B ω := by
  apply sub_nonneg.mpr
  apply h.cmi_mono_right (sites_mono hc.bounded hbc ω)
  rw [Finset.disjoint_iff_inter_eq_empty.mp (sites_disjoint ha hc hd ω)]

/-- A strong recovery for the large term and weak localization for the
smaller one give a lower comparison for a left probe and full right arm. -/
theorem increment_lower (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (had : Apart A D)
    (ha : Window P) (hi : closure P ⊆ leftArm r u) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Tendsto s atTop (𝓝 r)) (hN : Tendsto N atTop atTop)
    (ht : ProbeTrials Ω A D Q P (fun n => tube (N n*s n) 0 (N n*v)) N s)
    (hf : FiniteInfo Ω A Q) (hy : y < mutualInfo Ω A Q - mutualInfo Ω A D) :
    ∀ᶠ n in atTop, y <
      mutualCost (planeEntropy ν) (magnify (N n) P) (tube (N n*s n) 0 (N n*v)) -
      mutualCost (planeEntropy ν) (magnify (N n) P) (ball 0 (N n*s n)) := by
  let U := fun n => magnify (N n) P
  let V := fun n => tube (N n*s n) 0 (N n*v)
  let B := fun n => ball (0 : ℂ) (N n*s n)
  let F := fun n => if 0 < N n then
    sampleInfo (planeEntropy ν) (U n) (V n) - sampleInfo (planeEntropy ν) (U n) (B n)
    else 0
  have hV (n) : Window (V n) := window_tube _ _ _
  have hB (n) : Window (B n) := window_ball _ _
  have hN' := hN.eventually (eventually_gt_atTop 0)
  have hd := eventually_arm_disjoint ha hi hu hv hs hN
  have hint (n) : Integrable (F n) law := by
    by_cases hn : 0 < N n
    · unfold F
      rw [ite_eq_left hn]
      exact (sampleInfo_average (planeEntropy_empty ν) (ha.magnify hn) (hV n)).1.sub
        (sampleInfo_average (planeEntropy_empty ν) (ha.magnify hn) (hB n)).1
    · unfold F
      rw [ite_eq_right hn]
      exact integrable_zero _ _ _
  have hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ F n ω := by
    filter_upwards [hd,hN'] with n hd hn
    unfold F
    rw [ite_eq_left hn]
    exact diff_nonneg (planeEntropy_submodular ν) (ha.magnify hn) (hV n)
      (ball_subset_tube _ (mul_nonneg hn.le hv)) hd
  have hle : ∀ᶠ n in atTop, ∀ ω,
      (testPair P V N ω n).cost ν - (diskPair P N s ω n).cost ν ≤ F n ω := by
    filter_upwards [hd,hN'] with n hd hn
    intro ω
    have hb := (hd.mono_right (ball_subset_tube _ (mul_nonneg hn.le hv))).symm
    unfold F
    rw [testPair,diskPair,pair_eq ν (ha.magnify hn) (hV n) hd,
      pair_eq ν (hB n) (ha.magnify hn) hb,ite_eq_left hn,Pi.sub_apply]
    exact le_of_eq (congrArg (_ - ·) (cmi_symm _ _ _ _))
  have he := ht.average_lower ν hΩ had ha hi hr hs hN le_rfl hf hint hn hle hy
  filter_upwards [he,hN'] with n he hn
  obtain ⟨h₁,he₁⟩ := sampleInfo_average (planeEntropy_empty ν) (ha.magnify hn) (hV n)
  obtain ⟨h₂,he₂⟩ := sampleInfo_average (planeEntropy_empty ν) (ha.magnify hn) (hB n)
  unfold F at he
  simp only [ite_eq_left hn,Pi.sub_apply,U] at he
  rw [integral_sub h₁ h₂, he₁, he₂] at he
  exact he

end UniqueCFT.ContactTransfer
end
