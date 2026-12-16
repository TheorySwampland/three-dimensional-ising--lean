module

public import UniqueCFT.Entropy.Contact.Covariance
import Mathlib.Tactic.Ring

/-! The contact profile at two scales. This transport uses the
identification of the nets at different scales, with no assumption that
a single state is dilation invariant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra Metric Set Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M N : Set ℂ → VonNeumannAlgebra H} {k g r : ℝ}

theorem preimage_scale_disk (hk : 0 < k) (r : ℝ) :
    (fun z => k • z) ⁻¹' diskAt (k*r) 0 = diskAt r 0 := by
  ext z
  simp only [diskAt_zero,mem_preimage,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos hk,mul_lt_mul_iff_right₀ hk]

theorem preimage_scale_openWing (hk : 0 < k) (r a b : ℝ) :
    (fun z => k • z) ⁻¹' openWing (k*r) (k*a) (k*b) = openWing r a b := by
  ext z
  simp only [openWing,mem_preimage,Set.mem_sdiff,scale_tube hk,mem_closedBall,dist_zero_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos hk,mul_le_mul_iff_right₀ hk]

namespace PlanarMap

theorem cut_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (r u v : ℝ) :
    cutContact Ω M (k*r) 0 (k*u) (k*v) = cutContact Ω N r 0 u v := by
  apply h.cut hΩ (preimage_scale_disk hk r)
  · simpa only [leftAt_zero,leftArm,mul_zero,mul_neg] using preimage_scale_openWing hk r (-u) 0
  · simpa only [rightAt_zero,rightArm,mul_zero] using preimage_scale_openWing hk r 0 v

theorem contact_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (r u v : ℝ) :
    netContact Ω M (k*r) (k*u) (k*v) = netContact Ω N r u v := by
  have hpos (a : ℝ) : 0 < k*a ↔ 0 < a := by
    simpa only [mul_zero] using (show k*0 < k*a ↔ 0 < a from mul_lt_mul_iff_right₀ hk)
  simp only [netContact,hpos,h.cut_scale hΩ hk]

theorem bound_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (hb : ContactBound Ω M (k*r) g) : ContactBound Ω N r (k*g) := by
  intro u v hu hv
  have he := hb _ _ (mul_pos hk hu) (mul_pos hk hv)
  rw [h.cut_scale hΩ hk,← mul_min_of_nonneg _ _ hk.le,mul_comm k (min u v),mul_assoc] at he
  exact he

/-- Equality of the half-arm readings follows by reindexing the finite
tests. This step does not require any short-arm bound. -/
theorem limit_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) (r u : ℝ) :
    armLimit (netContact Ω M (k*r)) (k*u) = armLimit (netContact Ω N r) u := by
  apply congrArg sSup
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v/k,div_nonneg hv hk.le,by
      rw [← h.contact_scale hΩ hk r u (v/k),mul_div_cancel₀ _ hk.ne']⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨k*v,mul_nonneg hk.le hv,h.contact_scale hΩ hk r u v⟩

/-- The dimensionless initial slope is unchanged under the change of
frame. The assertion is conditional only on existence of the arm laws. -/
theorem slope_scale (h : PlanarMap Ω M N (fun z => k • z)) (hΩ : ‖Ω‖ = 1)
    (hk : 0 < k) {g' : ℝ}
    (hm : ArmLaw (netContact Ω M (k*r)) g) (hn : ArmLaw (netContact Ω N r) g') :
    k * armSlope (netContact Ω M (k*r)) = armSlope (netContact Ω N r) := by
  have ht : Tendsto (fun u : ℝ => k*u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    rotate_left
    ·
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos hk hu
    simpa only [mul_zero] using
      (show Tendsto (fun u : ℝ => k*u) (𝓝[>] 0) (𝓝 (k*0)) from
        tendsto_const_nhds.mul nhdsWithin_le_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq ((hm.tendsto_slope.comp ht).const_mul k)
    hn.tendsto_slope ?_
  apply Eventually.of_forall
  intro u
  simp only [Function.comp_apply,h.limit_scale hΩ hk]
  rw [← mul_div_assoc,mul_div_mul_left _ _ hk.ne']

end PlanarMap
end UniqueCFT.Entropy.Sweep
end
