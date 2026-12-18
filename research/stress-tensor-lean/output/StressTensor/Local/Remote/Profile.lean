module
public import StressTensor.Local.Remote.Scale
public import StressTensor.Local.Remote.Support

/-! In the detector coordinates u the magnetic test has continuum
profile δ³ √(δ^(-2Δ)) f(δu+y). The moving support stays strictly inside
the larger detector even for off-grid macroscopic centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Remote

open Filter Metric MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ δ : ℝ} {R : ℕ → ℝ} {s : ℕ → ℕ}
    {x : ℕ → Site} {M L : ℕ} {y : Point 2} {f : RealTest}

def profile (δ Δ : ℝ) (y : Point 2) (f : RealTest) (u : Point 2) : ℝ :=
  factor δ Δ * f (δ • u + y)

theorem profile_continuous (δ Δ : ℝ) (y : Point 2) (f : RealTest) :
    Continuous (profile δ Δ y f) := by
  have hg : Continuous (fun u : Point 2 => δ • u + y) := by fun_prop
  exact continuous_const.mul (f.continuous.comp hg)

theorem profile_outside (hδ : 0 < δ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L})
    {u : Point 2} (hu : (L:ℝ) ≤ ‖u‖) : profile δ Δ y f u = 0 := by
  suffices h : f (δ • u + y) = 0 by rw [profile,h,mul_zero]
  by_contra he
  have ht := (hf (subset_tsupport _ he)).2
  rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg hδ.le] at ht
  exact ht.not_ge (mul_le_mul_of_nonneg_left hu hδ.le)

theorem profile_memLp (hδ : 0 < δ)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    MemLp (profile δ Δ y f) 2 volume := by
  have hc := profile_continuous δ Δ y f
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  apply Continuous.integrable_of_hasCompactSupport (hc.pow 2)
  refine (isCompact_closedBall (0 : Point 2) L).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal ?_ isClosed_closedBall)
  intro u hu
  rw [mem_closedBall, dist_zero_right]
  by_contra! he
  apply hu
  change profile δ Δ y f u ^ 2 = 0
  rw [profile_outside hδ hf he.le, zero_pow (by decide : 2 ≠ 0)]

theorem spatial_sensor (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {R : ℝ} {x : Site} {s : ℕ} (hs : 0 < s)
    (hf : ∀ i, i ∉ Grid.Box s L → f (latticePoint R⁻¹ (i + x)) = 0) (u : Point 2) :
    Grid.spatial s L (sensor ν z f R x s L) u =
      scale ν z R s * f (latticePoint R⁻¹ ((Grid.grid s).site u + x)) := by
  simp only [Grid.spatial, Grid.entry, Grid.width_eq s hs]
  split
  · rw [sensor_apply, coefficient]
  · next h => rw [hf _ h, mul_zero]

theorem tendsto_spatial (h : IsMagneticCFTLimit ν z μ W Δ)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y)) (hML : M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) (u : Point 2) :
    Tendsto (fun n => Grid.spatial (s n) L (sensor ν z f (R n) (x n) (s n) L) u)
      atTop (𝓝 (profile δ Δ y f u)) := by
  have hg := (UniqueCFT.Sampling.tendsto_site Grid.vanishes Grid.grid u).comp hs
  have hv := (hratio.smul hg).add hx
  have ht := (tendsto_scale h hR hratio hδ).mul ((f.continuous.tendsto _).comp hv)
  refine ht.congr' ?_
  filter_upwards [eventually_annulus hR hs hratio hδ hx hML hf,
    hs.eventually (eventually_gt_atTop 0)] with n hn hsn
  rw [spatial_sensor ν z hsn (fun _ hi => by_contra fun he => hi (hn _ he).2), position hsn]
  rfl

end StressTensor.Local.Remote
end
