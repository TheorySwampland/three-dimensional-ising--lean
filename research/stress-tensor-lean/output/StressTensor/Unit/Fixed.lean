module

public import StressTensor.Unit.Cell
public import StressTensor.Unit.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same fixed calibration applies at all outer radii. The coefficient
has a power error even when convergence to the limiting field is qualitative. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unit

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement StressTensor.Mirror
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : ℝ → ℝ → E} {Y : ℝ → E} {c L : ℝ → ℝ} {τ ℓ B : ℝ}

/-- Changing c(S) to its fixed limit only costs the same power error.
The estimate on Y is needed at one radius at a time. -/
theorem ExteriorEstimate.of_rate (h : ExteriorEstimate P Y c τ) (hτ : 0 < τ)
    (h_rate : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℝ in atTop, |c R - -1 / ℓ| ≤ C * R ^ (-τ))
    (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖Y t‖ ≤ B) :
    ExteriorEstimate P Y (fun _ => -1 / ℓ) τ := by
  intro ρ hρ
  obtain ⟨N, hN, he⟩ := h ρ hρ
  obtain ⟨C, hC, hc⟩ := h_rate
  obtain ⟨s, hs⟩ := eventually_atTop.1 hc
  have htop : Tendsto (fun R : ℝ => ρ * R) atTop atTop :=
    tendsto_id.const_mul_atTop hρ
  refine ⟨N + C * |B| / ρ ^ 3, by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop s, he, htop.eventually hb]
    with R hr hs' hR hy S hRS hS
  have hi : |c S - -1 / ℓ| ≤ C * R ^ (-τ) :=
    (hs _ (hs'.trans hRS)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hRS (neg_nonpos.mpr hτ.le)) hC)
  have hu : ‖Y (ρ * R)‖ ≤ |B| / (ρ * R) ^ 3 :=
    (le_div_iff₀' (by positivity)).mpr (hy.trans (le_abs_self _))
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c S • Y (ρ * R)) _).trans
    (add_le_add (hR S hRS hS) ?_)
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul hi hu (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [show (-3 : ℝ) - τ = -3 + -τ by ring, Real.rpow_add hr,
    Real.rpow_neg hr.le 3, Real.rpow_ofNat]
  field_simp

theorem ExteriorEstimate.fixed (h : ExteriorEstimate P Y c τ) (hτ : 0 < τ)
    (hf : Fixed c L τ ℓ) (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖Y t‖ ≤ B) :
    ExteriorEstimate P Y (fun _ => -1 / ℓ) τ :=
  h.of_rate hτ hf.rate hb

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {K : MixedKernel} {T : StressInsertion} {d f : ℝ} {U : ℝ → ℝ × ℝ}
    {A D F : Cell} {j : Channel}

/-- The hypotheses of the one-channel argument, stated before the
coefficient or its limiting unit is chosen. -/
structure Cell.Estimate (A : Cell) (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (K : MixedKernel) (j : Channel) (τ : ℝ) : Prop where
  geometry : ∃ l ω δ, Regime l ω δ τ ∧ A.Size ν l ω ∧ A.MirrorFit ν j δ
  probe : ∃ w : PolarizedWindow K j.polarization, A.Response ν z w τ

theorem Cell.Estimate.power (h : A.Estimate ν z K j τ) : 0 < τ := by
  obtain ⟨_, _, _, hr, _⟩ := h.geometry
  exact hr.power

theorem Cell.Estimate.fixed (h : A.Estimate ν z K j τ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hu : ∀ᶠ R in atTop, 0 < j.amount (U R)) (hx : MovingScaleLimit ν z U K) :
    ∃ c ℓ, ExteriorEstimate (A.exterior ν) (forecast ν j.support) c τ ∧
      Fixed c (fun R => j.amount (U R)) τ ℓ := by
  obtain ⟨_, _, _, hr, hs, hm⟩ := h.geometry
  obtain ⟨w, hw⟩ := h.probe
  exact Cell.fixed_of_moving hl hu hr hs hm hw hx

/-- Both the affine cells and the measured unit use the same original
spin observable. Here the latter has been removed from the error. -/
theorem Cell.Estimate.fixed_exterior (h : A.Estimate ν z K j τ)
    (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hu : ∀ᶠ R in atTop, 0 < j.amount (U R)) (hx : MovingScaleLimit ν z U K)
    (hb : ∀ᶠ t : ℝ in atTop, t ^ 3 * ‖forecast ν j.support t‖ ≤ B * j.amount (U t)) :
    ∃ ℓ, (0 < ℓ ∧ Tendsto (fun R => j.amount (U R)) atTop (𝓝 ℓ)) ∧
      ExteriorEstimate (A.exterior ν) (forecast ν j.support) (fun _ => -1 / ℓ) τ := by
  obtain ⟨c, ℓ, he, hf⟩ := h.fixed hl hu hx
  exact ⟨ℓ, ⟨hf.positive, hf.scale⟩, he.fixed h.power hf (bounded_of_scale _ hf.scale hb)⟩

/-- Fix both units simultaneously. The hypotheses are entirely prior
to the choice of ℓ. The moving-site criterion gives the two distinct
site quantifiers of the challenge. -/
theorem fixed_pair (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hu : ∀ᶠ R in atTop, 0 < (U R).1 ∧ 0 < (U R).2)
    (hx : MovingScaleLimit ν z U K)
    (hd : D.Estimate ν z K .bond d) (hf : F.Estimate ν z K .face f) :
    ∃ ℓ : ℝ × ℝ, 0 < ℓ.1 ∧ 0 < ℓ.2 ∧ Tendsto U atTop (𝓝 ℓ) ∧ MovingLimit ν z ℓ K ∧
      ∀ T : StressInsertion, SmearedScaleLimit ν z U T → HasSmearedLimit ν z ℓ T := by
  obtain ⟨_, a, _, ha⟩ := hd.fixed hl (hu.mono fun _ h => h.1) hx
  obtain ⟨_, b, _, hb⟩ := hf.fixed hl (hu.mono fun _ h => h.2) hx
  have ht : Tendsto U atTop (𝓝 (a, b)) := ha.scale.prodMk_nhds hb.scale
  exact ⟨(a, b), ha.positive, hb.positive, ht, hx.fixed ⟨ha.positive, hb.positive⟩ ht,
    fun _ h => h.fixed ⟨ha.positive, hb.positive⟩ ht⟩

end StressTensor.Unit
end
