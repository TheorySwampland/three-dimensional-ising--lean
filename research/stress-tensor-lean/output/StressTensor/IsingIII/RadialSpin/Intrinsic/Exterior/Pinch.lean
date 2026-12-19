module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Continuity
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Support

/-! Positive normalized windows may have unrelated profiles and shrink
at unrelated speeds. Their projections converge strongly on the same sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {Y : Config 2 n} {f : Fin n → ℕ → RealTest} {F : Ambient (Probe.law η p)}

#check @exterior_window_support
#check @exterior_average_bound
#check @window_average
#check @window_integrable
#check @exteriorProduct_continuous
#check @windowProduct_inner
#check @exterior_pair
#check @Metric.tendsto_nhds
#check @Real.dist_eq
#check @dist_eq_norm
#check @lt_add_one
#check @add_pos_of_nonneg_of_pos
#check @div_mul_cancel₀
#check @mul_lt_mul_of_pos_left
#check @inner_sub_left
#check @real_inner_self_eq_norm_sq
#check @abs_of_nonneg
#check @sq_nonneg
#check @sq
#check @norm_pos_iff
#check @le_of_mul_le_mul_right
#check @half_lt_self
#check @Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right
#check @below_inside

theorem exterior_pinch_bound (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hf : ∀ i, Joint.Pinches (Y i) (f i)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ F ∈ localSpace (Probe.law η p) (inside 1),
      |⟪windowProduct h p ha (fun i => f i k), F⟫ - ⟪(exterior h p ha Y).val, F⟫| ≤ ε * ‖F‖ := by
  obtain ⟨s, hs, ho, hd, ht⟩ := exterior_window_support hi hy hf
  filter_upwards [ht, exterior_average_bound hf (exteriorProduct_continuous h p ha n s) hε]
    with k hk hh F hF
  rw [window_average h p ha (g := fun i => f i k) hs hk.1 hk.2.1 hk.2.2 hF,
    exterior_pair h p ha hs ho hd hF]
  exact hh F (window_integrable h p ha (g := fun i => f i k) hk.1 s F)

/-- The product is in physical units, including for the empty configuration. -/
theorem exterior_pinch (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hf : ∀ i, Joint.Pinches (Y i) (f i))
    (hF : F ∈ localSpace (Probe.law η p) (inside 1)) :
    Tendsto (fun k => ∫ ω, F ω * ∏ i, Joint.probeScale η p * ω (f i k)
      ∂(Probe.law η p).toMeasure) atTop (𝓝 ⟪(exterior h p ha Y).val, F⟫) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hn : 0 < ‖F‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hd := div_pos hε hn
  filter_upwards [exterior_pinch_bound h p ha hi hy hf hd] with k hk
  have he := hk F hF
  rw [windowProduct_inner] at he
  rw [Real.dist_eq]
  refine he.trans_lt ?_
  exact (mul_lt_mul_of_pos_left (lt_add_one ‖F‖) hd).trans_eq (div_mul_cancel₀ _ hn.ne')

theorem exterior_pinch_strong (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hf : ∀ i, Joint.Pinches (Y i) (f i)) :
    Tendsto (fun k => (sphere (Probe.law η p)).orthogonalProjectionOnto
      (windowProduct h p ha (fun i => f i k))) atTop (𝓝 (exterior h p ha Y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [exterior_pinch_bound h p ha hi hy hf (half_pos hε)] with k hk
  let P := sphere (Probe.law η p)
  let B := windowProduct h p ha (fun i => f i k)
  let X := P.orthogonalProjectionOnto B - exterior h p ha Y
  have he : ⟪X, X⟫ = ⟪B, X.val⟫ - ⟪(exterior h p ha Y).val, X.val⟫ := by
    change ⟪P.orthogonalProjectionOnto B - exterior h p ha Y, X⟫ = _
    rw [inner_sub_left]
    exact congrArg (fun z => z - ⟪exterior h p ha Y, X⟫)
      (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right X B)
  have hb := hk X.val (below_inside _ X.property)
  change |⟪B, X.val⟫ - ⟪(exterior h p ha Y).val, X.val⟫| ≤ ε/2 * ‖X‖ at hb
  rw [← he, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at hb
  rw [dist_eq_norm]
  change ‖X‖ < ε
  by_cases hz : X = 0
  · rw [hz, norm_zero]
    exact hε
  exact (le_of_mul_le_mul_right hb (norm_pos_iff.mpr hz)).trans_lt (half_lt_self hε)

#check @exterior_pinch_bound
#check @exterior_pinch
#check @exterior_pinch_strong
#print axioms exterior_pinch_bound
#print axioms exterior_pinch
#print axioms exterior_pinch_strong

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
