module

public import StressTensor.Local.Embedding.Along
public import StressTensor.Local.Embed
public import StressTensor.Local.Remote.Scale
public import StressTensor.Ward.Probe
import UniqueCFT.Lattice.Even.WickLimit
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Zero padding and masking a magnetic window commute with the physical
site embedding. A common compact majorant gives strong convergence. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Embedding

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Sampling
open scoped Topology RealInnerProductSpace

theorem spatial_probe (ν : CriticalState) (z : ℝ → NormalizationFactor) (f : RealTest)
    (a : ℝ) {s M : ℕ} (hs : 0 < s) {D : Finset Site} (hD : D ⊆ Grid.Box s M)
    (T : Finset ↥D) (u : Point 2) :
    Grid.spatial s M (embed hD (Affine.select T
      (Ward.probe D (Affine.strength ν s) z a f) 0)) u =
      if (Grid.grid s).site u ∈ T.image Subtype.val then
        Remote.scale ν z a⁻¹ s * f (latticePoint a ((Grid.grid s).site u)) else 0 := by
  let i := (Grid.grid s).site u
  unfold Grid.spatial Grid.entry
  by_cases hi : i ∈ D
  · have he : i ∈ T.image Subtype.val ↔ (⟨i,hi⟩ : ↥D) ∈ T := by
      rw [Finset.mem_image]
      exact ⟨fun ⟨j,hj,h⟩ => (show j = ⟨i,hi⟩ from Subtype.ext h) ▸ hj,
        fun h => ⟨⟨i,hi⟩,h,rfl⟩⟩
    rw [dite_eq_left (hD hi), congrArg (fun w : ℝ => Real.sqrt (w^3)) (Grid.width_eq s hs), embed_apply, extension,
      dite_eq_left hi, Affine.select_apply]
    by_cases h : (⟨i,hi⟩ : ↥D) ∈ T
    · rw [ite_eq_left h, ite_eq_left (he.mpr h)]
      have hh := Remote.coefficient ν z a⁻¹ s i (f (latticePoint a i))
      rw [inv_inv] at hh
      exact hh
    rw [ite_eq_right h, ite_eq_right (mt he.mp h)]
    simp
  have he : i ∉ T.image Subtype.val := by
    rintro hx
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp hx
    exact hi (he ▸ j.property)
  rw [ite_eq_right he]
  split
  · rw [embed_apply, extension, dite_eq_right hi, mul_zero]
  rfl

theorem spatial_strong {s : ℕ → ℕ} {M : ℕ} (hs : Tendsto s atTop atTop)
    (v : ∀ n, Affine.Space (Grid.Box (s n) M)) {Y : Point 2 → ℝ}
    (ht : ∀ᵐ x ∂volume, Tendsto (fun n => Grid.spatial (s n) M (v n) x) atTop (𝓝 (Y x)))
    {B : ℝ} (hb : ∀ᶠ n in atTop, ∀ x, |Grid.spatial (s n) M (v n) x| ≤ B) :
    ∃ w : Grid.Physical, Tendsto (fun n => Grid.siteLift (s n) M (v n)) atTop (𝓝 w) ∧
      w =ᵐ[volume] Y := by
  let S := Metric.closedBall (0 : Point 2) ((M:ℝ)+1)
  let g := S.indicator (fun _ => B)
  have hg : MemLp g 2 volume := memLp_indicator_const 2
    measurableSet_closedBall.nullMeasurableSet _
      (Or.inr (isCompact_closedBall _ _).measure_lt_top.ne)
  have ha (n : ℕ) := (Grid.spatial_measurable (s n) M (v n)).aestronglyMeasurable
    (μ := volume)
  have hbound : ∀ᶠ n in atTop, ∀ x, |Grid.spatial (s n) M (v n) x| ≤ g x := by
    filter_upwards [hb,hs.eventually (eventually_gt_atTop 0)] with n hn hp x
    by_cases hx : x ∈ S
    · rw [show g x = B from Set.indicator_of_mem hx _]
      exact hn x
    have hh : (Grid.grid (s n)).site x ∉ Grid.Box (s n) M := fun he =>
      hx (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact Grid.grid_support hp he))
    simp only [g, Set.indicator_of_notMem hx, Grid.spatial, Grid.entry,
      dite_eq_right hh, abs_zero, le_refl]
  have hy : MemLp Y 2 volume := by
    refine hg.mono' (aestronglyMeasurable_of_tendsto_ae atTop ha ht) ?_
    filter_upwards [ht] with x hx
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hx.abs (hbound.mono fun _ hu => hu x)
  have hl := tendsto_sq_error_of_majorant ha hg
    (.of_forall fun x => hbound.mono fun _ hu => hu x)
    (hbound.mono fun _ hn => .of_forall hn) ht
  let w := hy.toLp Y
  refine ⟨w,?_,hy.coeFn_toLp⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he (n : ℕ) : (∫ x, (Grid.spatial (s n) M (v n) x - Y x)^2) =
      ‖Grid.siteLift (s n) M (v n) - w‖^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (Grid.siteLift (s n) M (v n)) w,
      Grid.siteLift_spatial (s n) M (v n),hy.coeFn_toLp] with x h h₁ h₂
    rw [Real.inner_apply,h,Pi.sub_apply,h₁,show w x = _ from h₂,sq]
  simpa only [he, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hl.sqrt

end StressTensor.Local.Embedding
end
