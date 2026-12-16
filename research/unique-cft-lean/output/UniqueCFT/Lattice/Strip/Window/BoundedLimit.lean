module

public import UniqueCFT.Lattice.Strip.Window.PositiveLimit
public import UniqueCFT.Lattice.Strip.Window.ScalarLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Passing from bounded convergent approximations to an L² limit.
Their mean absolute errors can be estimated at different fixed physical
resolutions. The original sequence is never replaced by a diagonal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : ℕ → Ω → ℝ} {K : ℝ}

theorem bounded_l2_limit (hf : ∀ n, MemLp (f n) 2 μ)
    (hK : 0 ≤ K) (hb : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ K)
    {u : Ω → ℝ} (ht : TendstoInMeasure μ f atTop u) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (hf n).toLp _) atTop (𝓝 v) := by
  have hm n := (hf n).aestronglyMeasurable
  have hu : MemLp u 2 μ := by
    apply MemLp.of_bound (ht.aestronglyMeasurable hm) K
    obtain ⟨φ, hφ, h⟩ := ht.exists_seq_tendsto_ae
    filter_upwards [h] with ω hω
    rw [Real.norm_eq_abs]
    exact le_of_tendsto hω.abs ((hφ.tendsto_atTop.eventually hb).mono fun _ hn => hn ω)
  let h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 μ := memLp_const _
  let x := h1.toLp _
  refine ⟨hu.toLp _, l2_mul_of_measure hK hm
    (hb.mono fun _ hn => .of_forall hn) (tendsto_const_nhds (x := x)) ?_ ht ?_⟩
  · intro n
    filter_upwards [(hf n).coeFn_toLp, h1.coeFn_toLp] with ω h hx
    change x ω = 1 at hx
    rw [h, hx, mul_one]
  · filter_upwards [hu.coeFn_toLp, h1.coeFn_toLp] with ω h hx
    change x ω = 1 at hx
    rw [h, hx, mul_one]

theorem error_sq {u v : Ω → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ)
    (hb : ∀ ω, |u ω| ≤ K) (hc : ∀ ω, |v ω| ≤ K) :
    dist (hu.toLp _) (hv.toLp _) ^ 2 ≤ (2 * K) * ∫ ω, |u ω - v ω| ∂μ := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
  have h : (∫ ω, inner ℝ ((hu.toLp _ - hv.toLp _) ω) ((hu.toLp _ - hv.toLp _) ω) ∂μ) =
      ∫ ω, (u ω - v ω) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp, Lp.coeFn_sub (hu.toLp _) (hv.toLp _)]
      with ω h₁ h₂ h₃
    rw [h₃, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq]
  rw [h]
  refine integral_mono (hu.sub hv).integrable_sq
    (((hu.sub hv).integrable (by norm_num)).abs.const_mul _) ?_
  intro ω
  change (u ω - v ω) ^ 2 ≤ 2 * K * |u ω - v ω|
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans ((add_le_add (hb ω) (hc ω)).trans_eq (two_mul _).symm)) (abs_nonneg _)

theorem bounded_limit (hf : ∀ n, MemLp (f n) 2 μ)
    (hK : 0 < K) (hb : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℕ → Ω → ℝ, (∀ n, MemLp (g n) 2 μ) ∧
      PositiveLimit μ g ∧ (∀ᶠ n in atTop, ∀ ω, |g n ω| ≤ K) ∧
      ∀ᶠ n in atTop, (∫ ω, |f n ω - g n ω| ∂μ) ≤ δ) :
    ∃ v : Lp ℝ 2 μ, Tendsto (fun n => (hf n).toLp _) atTop (𝓝 v) ∧
      TendstoInMeasure μ f atTop v := by
  suffices hs : CauchySeq (fun n => (hf n).toLp _) by
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hs
    exact ⟨v, hv, (tendstoInMeasure_of_tendsto_Lp hv).congr_left fun n => (hf n).coeFn_toLp⟩
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨g, hg, ⟨u, hu, _⟩, hc, he⟩ := h ((ε / 4) ^ 2 / (2 * K)) (by positivity)
  obtain ⟨v, hv⟩ := bounded_l2_limit hg hK.le hc hu
  have hn : ∀ᶠ n in atTop, dist ((hf n).toLp _) v < ε / 2 := by
    filter_upwards [hb, hc, he, Metric.tendsto_nhds.mp hv (ε / 4) (by positivity)]
      with n h₁ h₂ h₃ h₄
    have hs := (error_sq (hf n) (hg n) h₁ h₂).trans
      ((mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2 * K)).trans_eq
        (mul_div_cancel₀ _ (by positivity)))
    exact (dist_triangle _ ((hg n).toLp _) _).trans_lt
      ((add_lt_add_of_le_of_lt (le_of_sq_le_sq hs (by positivity)) h₄).trans_eq (by ring))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hn
  refine ⟨N, fun m hm n hn => ?_⟩
  exact (dist_triangle_right _ _ v).trans_lt
    ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))

end Likelihood

end UniqueCFT.StripWindow
end
