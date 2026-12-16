module

public import UniqueCFT.Lattice.Strip.Window.Visible
public import UniqueCFT.Lattice.Strip.Window.BoundedLimit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The strong limit of the uncut likelihood is measurable in the
prescribed sigma algebra. Fixed cut limits lie in a closed L²
subspace, and at each accuracy one such limit is close enough. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : ℕ → Ω → ℝ} {K : ℝ}

theorem visible_bound (hm : m ≤ mΩ) (hf : ∀ n, MemLp (f n) 2 μ)
    (hK : 0 < K) (hb : ∀ᶠ n in atTop, ∀ ω, |f n ω| ≤ K)
    (h : ∀ δ : ℝ, 0 < δ → ∃ g : ℕ → Ω → ℝ, (∀ n, MemLp (g n) 2 μ) ∧
      Visible μ m g ∧ (∀ᶠ n in atTop, ∀ ω, |g n ω| ≤ K) ∧
      ∀ᶠ n in atTop, (∫ ω, |f n ω - g n ω| ∂μ) ≤ δ) :
    ∃ v : Lp ℝ 2 μ, AEStronglyMeasurable[m] v μ ∧
      Tendsto (fun n => (hf n).toLp _) atTop (𝓝 v) ∧ TendstoInMeasure μ f atTop v := by
  have hu := bounded_limit hf hK hb (fun δ hδ => by
    obtain ⟨g, hg, ht, hc, he⟩ := h δ hδ
    exact ⟨g, hg, ht.positive, hc, he⟩)
  obtain ⟨u, hu, ht⟩ := hu
  refine ⟨u, ?_, hu, ht⟩
  let A := {v : Lp ℝ 2 μ | AEStronglyMeasurable[m] v μ}
  have ha : IsClosed A := isClosed_aestronglyMeasurable hm
  change u ∈ A
  rw [← ha.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg, ⟨z, hz, hc, _⟩, hv, he⟩ := h ((ε / 2) ^ 2 / (2 * K)) (by positivity)
  obtain ⟨v, hvt⟩ := bounded_l2_limit hg hK.le hv hc
  have hve : TendstoInMeasure μ g atTop v :=
    (tendstoInMeasure_of_tendsto_Lp hvt).congr_left fun n => (hg n).coeFn_toLp
  refine ⟨v, ⟨z, hz.stronglyMeasurable, tendstoInMeasure_ae_unique hve hc⟩, ?_⟩
  apply lt_of_le_of_lt _ (half_lt_self hε)
  refine le_of_tendsto (hu.dist hvt) ?_
  filter_upwards [hb, hv, he] with n hn hn' hd
  have hs := (error_sq (hf n) (hg n) hn hn').trans
    ((mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * K)).trans_eq
      (mul_div_cancel₀ _ (by positivity)))
  exact le_of_sq_le_sq hs (half_pos hε).le

end Likelihood

end UniqueCFT.StripWindow
end
