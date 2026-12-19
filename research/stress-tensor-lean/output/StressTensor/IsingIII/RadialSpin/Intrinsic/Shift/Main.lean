module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Shift.Pair
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Exterior.Basic

/-! Translation of actual exterior magnetic records. A single choice of
small magnetic spheres works throughout a neighborhood of zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open Filter UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {n : ℕ} {Y : Config 2 n} {d : ℝ} {x : Space (Probe.law η p)}

theorem exteriorProduct_shift (Y : Config 2 n) (s : ℝ) (v : Point 2) :
    shiftLp ((Probe.full h p).isSubsequentialScalingLimit ha) (-v)
      (exteriorProduct h p ha Y s) = exteriorProduct h p ha (fun i => Y i - v) s := by
  simp only [exteriorProduct, map_smul, shift_magneticProduct, neg_add_eq_sub]

theorem exterior_shift_small (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (v : Point 2) :
    ∃ s : ℝ, 0 < s ∧ (∀ i j, i ≠ j → 2*s ≤ radius (Y i - Y j)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 1+s ≤ radius (Y i - t • v) := by
  obtain ⟨r, hr, ho, hd⟩ := (exterior_small hi hy).exists
  refine ⟨r/2, half_pos hr, fun i j hij => ?_, eventually_all.mpr fun i => ?_⟩
  · exact (mul_le_mul_of_nonneg_left (half_lt_self hr).le zero_le_two).trans (hd i j hij)
  have hc : Continuous (fun t : ℝ => radius (Y i - t • v)) := by unfold radius; fun_prop
  exact (hc.tendsto 0).eventually_const_le (by
    rw [zero_smul, sub_zero]
    exact (add_lt_add_right (half_lt_self hr) 1).trans_le (ho i))

/-- The common negative translation of the exterior points differentiates
to the positive radial descendant, in the original magnetic unit. -/
theorem exterior_deriv (hi : Function.Injective Y) (hy : ∀ i, 1 < radius (Y i))
    (hx : Mode (Probe.scale h p) d x) (v : Point 2) :
    HasDerivAt (fun t : ℝ => ⟪exterior h p ha (fun i => Y i - t • v), x⟫)
      ⟪exterior h p ha Y, descendant ((Probe.full h p).isSubsequentialScalingLimit ha)
        (Probe.scale h p) d v x⟫ 0 := by
  obtain ⟨s, hs, hd, ho⟩ := exterior_shift_small hi hy v
  have h₀ : ∀ i, 1+s ≤ radius (Y i) := by simpa using ho.self_of_nhds
  let hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  let y := descendant hμ (Probe.scale h p) d v x
  have hg : ∀ᶠ t : ℝ in 𝓝 0, shiftLp hμ (-(t • v)) (exteriorProduct h p ha Y s) ∈
      localSpace (Probe.law η p) (outside 1) := by
    filter_upwards [ho] with t ht
    rw [exteriorProduct_shift]
    exact exteriorProduct_outside h p ha hs ht
  change HasDerivAt _ ⟪(exterior h p ha Y).val, y.val⟫ _
  rw [exterior_pair h p ha hs h₀ hd (below_inside _ y.property)]
  refine (shift_pair_deriv hμ (Probe.conformal h p) hx v hg).congr_of_eventuallyEq ?_
  filter_upwards [ho] with t ht
  rw [exteriorProduct_shift]
  refine exterior_pair h p ha hs ht ?_ (below_inside _ x.property)
  intro i j hij
  rw [sub_sub_sub_cancel_right]
  exact hd i j hij

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
