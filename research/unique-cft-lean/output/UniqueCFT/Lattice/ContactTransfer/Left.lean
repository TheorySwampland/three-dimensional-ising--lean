module

public import UniqueCFT.Lattice.ContactTransfer.Window
public import UniqueCFT.Lattice.ContactTransfer.Increment
public import UniqueCFT.Entropy.Inner.Saturation.Clip

/-! Increase only the right probe to its full arm. The left probe is
retained, so the same fixed test can later be used over a radius interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Partition StripWindow PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Metric Set
open scoped Topology ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A D Q X : VonNeumannAlgebra H}
    {r u v y : ℝ} {L R : Set ℂ} {N : ℕ → ℝ}

theorem ProbeTrials.left_increment (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (had : Apart A D)
    (ha : ArmProbe r u v L R) (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hN : Tendsto N atTop atTop)
    (ht : ProbeTrials Ω A D Q R (diskAndLeft L N (fun _ => r)) N (fun _ => r))
    (hx : X ≤ A) (hf : FiniteInfo Ω X Q) (hy : y < mutualInfo Ω X Q - mutualInfo Ω A D) :
    ∀ᶠ n in atTop, y <
      Inner.probeInfo (planeEntropy ν) (magnify (N n) L) (N n*r) (N n*v) -
      Inner.probeInfo (planeEntropy ν) (magnify (N n) L) (N n*r) 0 := by
  simp only [Inner.probeInfo, tube_singleton, Complex.ofReal_zero]
  let U := fun n => magnify (N n) L
  let V := fun n => tube (N n*r) 0 (N n*v)
  let B := fun n => ball (0 : ℂ) (N n*r)
  let F := fun n => if 0 < N n then
    sampleInfo (planeEntropy ν) (U n) (V n) - sampleInfo (planeEntropy ν) (U n) (B n)
    else 0
  have hV (n) : Window (V n) := window_tube _ _ _
  have hB (n) : Window (B n) := window_ball _ _
  have hN' := hN.eventually (eventually_gt_atTop 0)
  have hd := eventually_arm_disjoint ha.left ha.left_inside hu hv (s := fun _ => r) tendsto_const_nhds hN
  have hint (n) : Integrable (F n) law := by
    by_cases hn : 0 < N n
    · unfold F
      rw [ite_eq_left hn]
      exact (sampleInfo_average (planeEntropy_empty ν) (ha.left.magnify hn) (hV n)).1.sub
        (sampleInfo_average (planeEntropy_empty ν) (ha.left.magnify hn) (hB n)).1
    · unfold F
      rw [ite_eq_right hn]
      exact integrable_zero _ _ _
  have hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ F n ω := by
    filter_upwards [hd,hN'] with n hd hn
    unfold F
    rw [ite_eq_left hn]
    exact diff_nonneg (planeEntropy_submodular ν) (ha.left.magnify hn) (hV n)
      (ball_subset_tube _ (mul_nonneg hn.le hv)) hd
  have hle : ∀ᶠ n in atTop, ∀ ω,
      (testPair R (diskAndLeft L N (fun _ => r)) N ω n).cost ν -
        (diskPair R N (fun _ => r) ω n).cost ν ≤ F n ω := by
    have he := eventually_pair_eq ν ha hu hv (s := fun _ => r) tendsto_const_nhds hN
    filter_upwards [hd,hN',he] with n hd hn he
    intro ω
    change (jointPair L R N (fun _ => r) ω n).cost ν - _ ≤ _
    rw [(he ω).1,(he ω).2,probe_difference _ hn ha.left]
    unfold F V U B
    rw [ite_eq_left hn,Pi.sub_apply,sampleInfo,sampleInfo,
      ← Inner.ball_union_wing _ (mul_nonneg hn.le hv),
      sites_union isBounded_ball (window_wing _ _ _).bounded,cmi_chain,
      Finset.empty_union,add_sub_cancel_left]
    have hr' := magnify_subset_wing hn (subset_closure.trans ha.right_inside)
    rw [mul_zero] at hr'
    apply (planeEntropy_submodular ν).cmi_mono_right
      (sites_mono (window_wing _ _ _).bounded hr' ω)
    rw [Finset.disjoint_iff_inter_eq_empty.mp (sites_disjoint (ha.left.magnify hn)
      (window_wing _ _ _) (hd.mono_right sdiff_subset) ω)]
    exact Finset.empty_subset _
  have he := ht.average_lower ν hΩ had ha.right ha.right_inside hr
    tendsto_const_nhds hN hx hf hint hn hle hy
  filter_upwards [he,hN'] with n he hn
  obtain ⟨h₁,he₁⟩ := sampleInfo_average (planeEntropy_empty ν) (ha.left.magnify hn) (hV n)
  obtain ⟨h₂,he₂⟩ := sampleInfo_average (planeEntropy_empty ν) (ha.left.magnify hn) (hB n)
  unfold F at he
  simp only [ite_eq_left hn,Pi.sub_apply,U] at he
  rw [integral_sub h₁ h₂, he₁, he₂] at he
  exact he

end UniqueCFT.ContactTransfer
end
