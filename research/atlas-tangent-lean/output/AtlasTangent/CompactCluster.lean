module

public import NonzeroQFT.OSClusterUnclip
public import NonzeroQFT.SelectionCrossCovariance
import all NonzeroQFT.OSCutoffClip
import NonzeroQFT.BalancedLimit

/-! The clipped product estimate works at large displacement in every
spacetime direction. Its finite-lattice input involves the full norm. -/

@[expose] public section
noncomputable section
namespace AtlasTangent

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory
open scoped Topology

/-- Keep the cross-covariance inequality before restricting translations to
the time-zero hyperplane. Take the weak limit at each fixed translation. -/
theorem compactClipCluster {ν : CriticalState} {N : ℕ → ℕ} {μ : FieldLaw}
    (ht : IsProbeTangent ν.val selectionProbe (fun j => (N j : ℝ)⁻¹) μ)
    (hd : SelectedPointwiseDecay ν N)
    {n m : ℕ} {B : ℝ} (hB : 0 ≤ B) (f : Fin n → RealTest) (g : Fin m → RealTest)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℝ))
    (hg : ∀ j, HasCompactSupport (g j : Point 2 → ℝ)) :
    Tendsto (clippedMomentCovariance μ B f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨D, hD, hkernel⟩ := hd
  choose C _ R _ hpair using fun i j =>
    absoluteCrossCovariance_le_of_pointwiseDecay ν hD (hf i) (hg j)
  let K := B ^ (n - 1) * B ^ (m - 1) * ∑ i, ∑ j, C i j
  have hnorm : Tendsto (fun v : Point 2 => ‖v‖) (cocompact (Point 2)) atTop :=
    tendsto_norm_cocompact_atTop
  have hbound : Tendsto (fun v : Point 2 => K / ‖v‖) (cocompact (Point 2)) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnorm
  have hfar : ∀ᶠ v in cocompact (Point 2), ∀ i j, R i j ≤ ‖v‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hnorm.eventually_ge_atTop (R i j)
  apply squeeze_zero_norm' _ hbound
  filter_upwards [hfar] with v hv
  rw [Real.norm_eq_abs]
  refine le_of_tendsto (tendsto_clippedMomentCovariance ht.2 hB f g v).abs ?_
  filter_upwards [hkernel] with k hk
  have hN : 0 < N k := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 k))
  obtain ⟨S, hS⟩ := abs_clippedMomentCovariance_cutoff_le_cross ν hN hB f g v hf hg
  refine hS.trans ?_
  simp only [K, mul_div_assoc, Finset.sum_div]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      hpair i j _ hN hk v (hv i j) S S) (by positivity)

end AtlasTangent
end
