module

public import StressTensor.Unit.Ratio.Power
import Mathlib.Tactic.Linarith

/-! The two mesh-independent powers are paid as h goes to zero. The
remaining term is paid first, as the lattice resolution goes to infinity
with h held fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit.Ratio

open Filter
open scoped Topology

variable {s : ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ → ℝ} {ω δ τ ρ : ℝ} {N : ℕ}

theorem Width.support (hw : Width s) (hω : ω < 1) (hρ : 0 < ρ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ R : ℝ in atTop, s h R * h^(-ω) ≤ ρ * R := by
  have ht : Tendsto (fun h : ℝ => 2 * h^(1 - ω)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (small_power (sub_pos.mpr hω)).const_mul 2
  filter_upwards [self_mem_nhdsWithin, hw, ht.eventually_le_const hρ] with h hh hu ht'
  filter_upwards [eventually_gt_atTop 0, hu.2] with R hR hs
  exact support_le hh hR hs ht'

theorem Width.cost (hw : Width s) (hω : 0 < ω) (hτ : 0 < τ)
    (hN : 3 < N) (hgap : 0 < δ - ω * (3 + δ)) (ρ : ℝ) :
    Tendsto (fun x : ℝ × ℝ =>
      ((2 : ℝ)^δ / ρ^(3 + δ)) * x.1^(δ - ω * (3 + δ)) +
      (x.1^(ω * ((N : ℝ) - 3)) + s x.1 x.2 ^ (-τ)) / ρ^3)
      ((𝓝[>] 0).curry atTop) (𝓝 0) := by
  have hf : Tendsto (Prod.fst : ℝ × ℝ → ℝ) ((𝓝[>] 0).curry atTop) (𝓝[>] 0) :=
    tendsto_fst.mono_left curry_le_prod
  have h₁ := ((small_power hgap).comp hf).const_mul ((2 : ℝ)^δ / ρ^(3 + δ))
  have h₂ := (small_power (mul_pos hω (sub_pos.mpr (by exact_mod_cast hN :
    (3 : ℝ) < (N : ℝ))))).comp hf
  have h₃ : Tendsto (fun x : ℝ × ℝ => s x.1 x.2 ^ (-τ))
      ((𝓝[>] 0).curry atTop) (𝓝 0) :=
    Tendsto.curry (f := fun h R => s h R ^ (-τ))
      (hw.mono fun _ hh => (tendsto_rpow_neg_atTop hτ).comp hh.1)
  simpa only [Function.comp_apply, mul_zero, zero_add, zero_div] using
    h₁.add ((h₂.add h₃).div_const (ρ^3))

theorem Estimate.scaled (he : Estimate s E ω δ τ N) (hw : Width s)
    (hn : ∀ h R t, 0 ≤ E h R t) (hω : 0 < ω) (hδ : 0 < δ) (hτ : 0 < τ)
    (hN : 3 < N) (hgap : 0 < δ - ω * (3 + δ)) (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ × ℝ => x.2^3 * E x.1 x.2 (ρ * x.2))
      ((𝓝[>] 0).curry atTop) (𝓝 0) := by
  have homega : ω < 1 := by
    by_contra! hu
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ 3 + δ by positivity)
    linarith only [h, hgap]
  obtain ⟨C, hC, hb⟩ := he
  have ht := (hw.cost hω hτ hN hgap ρ).const_mul C
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · apply eventually_curry_iff.mpr
    exact .of_forall fun h => (eventually_gt_atTop (0:ℝ)).mono fun R hR =>
      mul_nonneg (pow_nonneg hR.le _) (hn h R _)
  apply eventually_curry_iff.mpr
  filter_upwards [self_mem_nhdsWithin, hw, hb, hw.support homega hρ] with h hh hu hb' hr
  filter_upwards [eventually_gt_atTop 0, hu.1.eventually (eventually_gt_atTop 0), hu.2, hb', hr]
    with R hR hs hs' hbound hside
  exact (mul_le_mul_of_nonneg_left (hbound _ hside) (pow_nonneg hR.le 3)).trans
    ((mul_left_comm _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (scaled_bound hh hs hR hρ hδ hs') hC))

theorem Estimate.mesh (he : Estimate s E ω δ τ N) (hw : Width s)
    (hn : ∀ h R t, 0 ≤ E h R t) (hω : 0 < ω) (hδ : 0 < δ) (hτ : 0 < τ)
    (hN : 3 < N) (hgap : 0 < δ - ω * (3 + δ)) (hρ : 0 < ρ) :
    Tendsto (fun x : ℝ × ℝ => x.2⁻¹^3 * E x.1 x.2⁻¹ (ρ * x.2⁻¹))
      ((𝓝[>] 0).curry (𝓝[>] 0)) (𝓝 0) :=
  (he.scaled hw hn hω hδ hτ hN hgap hρ).comp invert

end StressTensor.Unit.Ratio
end
