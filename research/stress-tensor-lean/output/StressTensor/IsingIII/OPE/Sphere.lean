module

public import StressTensor.IsingIII.OPE.Exterior
public import StressTensor.Shear.Fusion.Limit
import Mathlib.Tactic.Linarith

/-! A centered radial remainder has the same norm in every orthogonal
frame. Projecting onto any translated exterior cube can only decrease
this norm, so the threshold is independent of both center and frame. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE

open Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Joint Shear Shear.Fusion Primary.Frame
open scoped Topology

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ c ρ s ε : ℝ} {hμ : IsSubsequentialScalingLimit ν q a μ}
    {D : ShellData μ} {e f : Point 2} (hcf : IsConformalField μ Δ)

/-- Remove the center using the exact radial evolution. -/
private def radialPair (D : ShellData μ) (ρ : ℝ) (e f : Point 2) (s : ℝ) : Space μ :=
  ((2*s)^(2*Δ) / s^3) • ((s^(2*Δ))⁻¹ •
    S hcf.1 (Real.log ρ - Real.log (2*s)) (pairState hcf.1 D e f))

private def radialLimit (D : ShellData μ) (ρ : ℝ) (e f : Point 2) : Space μ :=
  ((2:ℝ)^(2*Δ) * 2^3 * (ρ^3)⁻¹) • component hcf.1 3 (pairState hcf.1 D e f)

private theorem small_scale (hρ : 0 < ρ) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ 2*s ≤ ρ := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (half_pos hρ))] with s hs hb
  exact ⟨hs, by linarith only [show s < ρ/2 from hb]⟩

private theorem radialPair_eq (h : PairFrame hμ hcf.1 D) (p : Point 2)
    (he : radius e = 1) (hf : radius f = 1) (hs : 0 < s) (hb : 2*s ≤ ρ) :
    radialPair hcf D ρ e f s = ((2*s)^(2*Δ) / s^3) •
      shell hcf.1 ρ (shiftLp hμ (-p) (difference D p e f s)) := by
  rw [radialPair, h.record_scale hcf p hs he hf hb,
    inv_smul_smul₀ (Real.rpow_pos_of_pos hs (2*Δ)).ne']

private theorem radialPair_tendsto (h : PairFrame hμ hcf.1 D) (hρ : 0 < ρ)
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    Tendsto (radialPair hcf D ρ e f) (𝓝[>] 0) (𝓝 (radialLimit hcf D ρ e f)) := by
  refine (h.limit hcf 0 hρ he hf hd).congr' ?_
  filter_upwards [small_scale hρ] with s hs
  exact (radialPair_eq hcf h 0 he hf hs.1 hs.2).symm

private theorem radial_norm_eq (h : PairFrame hμ hcf.1 D) (ρ s : ℝ)
    (he : radius e = 1) (hf : radius f = 1) (hd : e ⬝ᵥ f = 0) :
    ‖radialPair hcf D ρ e f s - radialLimit hcf D ρ e f‖ =
      ‖radialPair hcf D ρ plus minus s - radialLimit hcf D ρ plus minus‖ := by
  refine propagate (P := fun u v =>
    ‖radialPair hcf D ρ u v s - radialLimit hcf D ρ u v‖ =
      ‖radialPair hcf D ρ plus minus s - radialLimit hcf D ρ plus minus‖) ?_ rfl he hf hd
  intro w u v hu hv _ ih
  refine Eq.trans ?_ ih
  rw [← (reflect hμ w).norm_map (radialPair hcf D ρ u v s - radialLimit hcf D ρ u v)]
  simp only [radialPair, radialLimit, map_sub, map_smul, h.reflect_state w hu hv,
    reflect_S, component_reflect hμ hcf]

/-- The exterior cube reads the radial state through a contraction.
The pointwise fusion limit determines the image of its leading term. -/
private theorem shellError_le (h : PairFrame hμ hcf.1 D) (hfu : ShellFusion D Δ c)
    (p : Point 2) (hρ : 0 < ρ) (he : radius e = 1) (hf : radius f = 1)
    (hd : e ⬝ᵥ f = 0) (hs : 0 < s) (hb : 2*s ≤ ρ) :
    ‖shellError D Δ c ρ p e f s‖ ≤
      ‖radialPair hcf D ρ e f s - radialLimit hcf D ρ e f‖ := by
  let A : Space μ →L[ℝ] Ambient μ :=
    (shiftLp hμ p).toContinuousLinearMap.comp ((cube ρ).comp
      ((move hcf.1 (-Real.log ρ)).toContinuousLinearMap.comp (sphere μ).subtypeL))
  have hA (v : Space μ) : ‖A v‖ ≤ ‖v‖ := by
    change ‖shiftLp hμ p (cube ρ (move hcf.1 (-Real.log ρ) v.val))‖ ≤ ‖v‖
    rw [LinearIsometry.norm_map]
    exact (cube_norm_le _ _).trans_eq (LinearIsometry.norm_map _ _)
  have ha (r : ℝ) (hr : 0 < r) (hr' : 2*r ≤ ρ) :
      A (radialPair hcf D ρ e f r) = ((2*r)^(2*Δ) / r^3) •
        (D.pairForecast p e r ρ - D.pairForecast p f r ρ) := by
    rw [radialPair_eq hcf h p he hf hr hr', map_smul, h.forecast hcf p hr he hf hr']
    rfl
  have hl : A (radialLimit hcf D ρ e f) = c • D.stress p ρ (Primary.shear e f) := by
    have ht := (A.continuous.tendsto _).comp (radialPair_tendsto hcf h hρ he hf hd)
    refine tendsto_nhds_unique (ht.congr' ?_) (hfu p ρ hρ e f he hf hd)
    filter_upwards [small_scale hρ] with r hr
    exact ha r hr.1 hr.2
  rw [shellError, ← ha s hs hb, ← hl, ← map_sub]
  exact hA _

/-- The same positive scale works for every center and every ordered
orthonormal pair, with one fixed exterior radius. -/
theorem eventually_shellError_lt (h : PairFrame hμ hcf.1 D) (hfu : ShellFusion D Δ c)
    (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ p e f : Point 2, radius e = 1 → radius f = 1 →
      e ⬝ᵥ f = 0 → ‖shellError D Δ c ρ p e f s‖ < ε := by
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp
    (radialPair_tendsto hcf h hρ plus_radius minus_radius plus_dot_minus)
  filter_upwards [small_scale hρ, ht.eventually_lt_const hε] with s hs hl p e f he hf hd
  refine (shellError_le hcf h hfu p hρ he hf hd hs.1 hs.2).trans_lt ?_
  rw [radial_norm_eq hcf h ρ s he hf hd]
  exact hl

end StressTensor.IsingIII.OPE
end
