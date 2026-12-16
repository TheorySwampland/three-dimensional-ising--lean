module

public import UniqueCFT.Entropy.Transfer.Diagonal
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity

/-!
# Common representatives on two sampling spaces

No restriction of an equivalence class to a diagonal is made. We
construct one measurable function representing both limits by taking
a subsequence of the same finite approximants in both spaces.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Entropy.Transfer

open MeasureTheory Filter
open scoped Topology

variable {Ω Ξ W : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} {x : Ω → W} {y : Ξ → W}
    {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν}

def CommonVersion (m : MeasurableSpace W) (x : Ω → W) (y : Ξ → W)
    (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) : Prop :=
  ∃ f : W → ℝ, Measurable[m] f ∧ (u =ᵐ[μ] f ∘ x) ∧ v =ᵐ[ν] f ∘ y

theorem common_version_of_approximation {m : MeasurableSpace W}
    (h : ∀ δ : ℝ, 0 < δ → ∃ (u' : Lp ℝ 2 μ) (v' : Lp ℝ 2 ν),
      CommonVersion m x y u' v' ∧ dist u u' ≤ δ ∧ dist v v' ≤ δ) :
    CommonVersion m x y u v := by
  let d (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose a b hab hu hv using fun n => h (d n) (by unfold d; positivity)
  choose f hf ha hb using hab
  have ht : Tendsto a atTop (𝓝 u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hu n)) hd
  have hs : Tendsto b atTop (𝓝 v) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hv n)) hd
  obtain ⟨r, hr, h₁⟩ := ((tendstoInMeasure_of_tendsto_Lp ht).congr_left ha).exists_seq_tendsto_ae
  obtain ⟨s, hs', h₂⟩ := (((tendstoInMeasure_of_tendsto_Lp hs).congr_left hb).comp
    hr.tendsto_atTop).exists_seq_tendsto_ae
  let F w := limsup (fun n => f (r (s n)) w) atTop
  refine ⟨F, Measurable.limsup (fun n => hf (r (s n))), ?_, ?_⟩
  · filter_upwards [h₁] with ω hω
    exact (hω.comp hs'.tendsto_atTop).limsup_eq.symm
  filter_upwards [h₂] with ω hω
  exact hω.limsup_eq.symm

end UniqueCFT.Entropy.Transfer
end
