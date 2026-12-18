module

public import StressTensor.Affine.Translation.Whole

/-! A fixed-width cancellation principle for a uniform bound on each
centered pairing. It includes all boundary centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open Filter QFTInfra.Foundation QFTModel.Ising3D
open Contact (physicalBox coarseSide_pos)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {R h : ℝ} {m : ℕ} {f : Fin m → RealTest}
    {U : ℝ → Site → Ward.Variation} {p : ℝ → ℝ}

def UniformCell (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (f : Fin m → RealTest) (R h : ℝ) (U : ℝ → Site → Ward.Variation) (p : ℝ → ℝ) : Prop :=
  ∀ᶠ a : ℝ in 𝓝[>] 0, ∀ (o : Offset (width h a))
    (j : Label (physicalBox R a) (width h a) o.val),
      |(Ward.experiment ν (physicalBox R a) (width h a) o.val z a f).pairing ν j
        (U a (center (physicalBox R a) (width h a) o.val j))| ≤ p a

theorem grid_limit (hR : 1 ≤ R) (hh : 0 < h) (hh' : h < 1)
    (hp : Tendsto p (𝓝[>] 0) (𝓝 0)) (hu : UniformCell ν z f R h U p) :
    Tendsto (Ward.grid ν z f R U h) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun a => (5*(2*R/h))^3 * |p a|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hp.abs.const_mul ((5*(2*R/h))^3)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hu,mesh_geometry hR hh hh' zero_lt_one] with a hf hg
  rw [Real.norm_eq_abs]
  exact offset_estimate (coarseSide_pos h a⁻¹) hg.2.1 hg.2.2.2.1
    (fun o j => (Ward.experiment ν (physicalBox R a) (width h a) o.val z a f).pairing ν j
      (U a (center (physicalBox R a) (width h a) o.val j))) (abs_nonneg _)
      (fun o j => (hf o j).trans (le_abs_self _))

theorem grid_vanishes (hR : 1 ≤ R)
    (hu : ∀ h : ℝ, 0 < h → h < 1 →
      ∃ p, Tendsto p (𝓝[>] 0) (𝓝 0) ∧ UniformCell ν z f R h U p) :
    Ward.Vanishes (Ward.grid ν z f R U) := by
  apply Ward.Vanishes.fixed
  filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (0:ℝ)<1 by norm_num) : Set.Iio (1:ℝ) ∈ 𝓝 (0:ℝ)) |> mem_nhdsWithin_of_mem_nhds] with w hw hw'
  obtain ⟨p,hp,hcell⟩ := hu w hw hw'
  exact grid_limit hR hw hw' hp hcell

end StressTensor.Affine.Translation
end

