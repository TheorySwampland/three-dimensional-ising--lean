module

public import UniqueCFT.Entropy.Inner.Half

/-! The unit weight recovers the exact straight-sweep excess and rate.
This identifies the normalization of the angular profile, independently
of stationary or limiting hypotheses beyond the lattice entropy laws. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner

open MeasureTheory Set Filter Metric
open scoped Topology

open Real

variable {S : Finset Site → ℝ} {c r v : ℝ}

theorem unitMask : Mask (angleMask (fun _ => 1)) 0 := by
  apply angleMask_valid measurable_const
  · exact fun _ _ => ⟨zero_le_one, le_rfl⟩
  · simp

theorem angleMask_one (r : ℝ) : angleMask (fun _ => 1) r = fun _ => 1 := rfl

theorem armLimit_one (h : StripEntropy S c) (hr : 0 < r) (hv : 0 ≤ v) :
    armLimit (relativeContact S r (fun _ => 1)) v = excess S r (v*r) := by
  have he := armLimit_split h hr unitMask (angleMask_add _ r) hv
  have hz : armLimit (relativeContact S r (fun _ => 0)) v = 0 := by
    have ha := relative_armLaw h hr unitMask.complement (by simp [angleMask])
    simp only [angleMask_one, sub_self] at ha
    refine tendsto_nhds_unique (ha.tendsto_limit hv)
      (tendsto_const_nhds.congr' (.of_forall fun _ => ?_))
    simp [weightedContact, capReading]
  simpa only [angleMask_one, sub_self, hz, add_zero] using he

theorem armSlope_one (h : StripEntropy S c) (hr : 0 < r) :
    armSlope (relativeContact S r (fun _ => 1)) = r * contactRate S r := by
  have ht : Tendsto (fun u : ℝ => u*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_mul] using
        (show Tendsto (fun u : ℝ => u*r) (𝓝[>] 0) (𝓝 (0*r)) from
          Tendsto.mul nhdsWithin_le_nhds tendsto_const_nhds)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos hu hr
  have ha : ArmLaw (relativeContact S r (fun _ => 1)) (r * contactRate S r) :=
    relative_armLaw h hr unitMask (angleMask_add _ r)
  refine tendsto_nhds_unique_of_eventuallyEq ha.tendsto_slope
    (((h.straightSweep hr).short_arm.comp ht).const_mul r) ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, armLimit_one h hr (le_of_lt hu), ← mul_div_assoc,
    mul_comm u r, mul_div_mul_left _ _ hr.ne']

theorem fullProfile_mass (h : StripEntropy S c) (hs : FlipInvariant S) (hr : 0 < r) :
    (∫ θ in Ioo 0 (π/2), fullProfile S r θ) = r * contactRate S r := by
  have he := (armSlope_angle h hr unitMask).trans (fullMean_half hs h.site unitMask r)
  simpa only [angleMask_one, one_mul, armSlope_one h hr] using he.symm

/-- Exact angular formula for the derivative in the relative length,
including the initial right derivative. -/
theorem excess_deriv_relative (h : StripEntropy S c) (hs : FlipInvariant S) (hr : 0 < r)
    (hv : 0 ≤ v) :
    HasDerivWithinAt (fun s => excess S r (s*r))
      (r * contactRate S r - ∫ θ in Ioo 0 (π/2), capProfile S r v θ) (Ici 0) v := by
  have hd := armLimit_deriv_angle h hr unitMask hv
  rw [← armSlope_angle h hr unitMask, angleMean_half hs h.site unitMask] at hd
  simp only [angleMask_one, one_mul, armSlope_one h hr] at hd
  exact hd.congr (fun _ hx => (armLimit_one h hr hx).symm) (armLimit_one h hr hv).symm

end UniqueCFT.Entropy.Sweep.Inner
end
