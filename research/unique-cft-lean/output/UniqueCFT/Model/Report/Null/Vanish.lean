module

public import UniqueCFT.Model.Report.Null.Mean
public import UniqueCFT.Conformal.Radial.ShellBox
import Mathlib.Tactic.Positivity

/-! Vanishing of every magnetic sphere coordinate makes a rapidly
localized table reading invisible under the true exterior law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter
open Lift _root_.UniqueCFT.Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Kernel A} {R Δ : ℝ} {Q : Site → (Site → A) → Law A} {a : A}
    {f : ℕ → (Site → A) → ℝ} {b : ℕ → ℝ}

theorem invisible_of_coordinates
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (hl : Lawful (table μ hL) Q a)
    (hf : ∀ j, Reads (box j) (f j)) (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j))
    (hz : ∀ d : ℝ, 0 ≤ d → HasCoordinate hcf.1 d
      (∑' j, readField μ hL a (box j) (f j)) 0) :
    (fun x => ∑' j, f j x) ∈ invisible Q a := by
  apply invisible_of_truncation hl hf hb hs
  intro d
  obtain ⟨C,hC,h⟩ := shell_box hμ hcf (fun j => readField_box μ hL hr a j (f j))
    (readField_summable μ hL a hb hs) hz d
  refine ⟨C,hC,fun k O ho x => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simpa [fixedMean,truncation] using hC
  have hy : (∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j)) ∈
      localSpace μ (insideAt 0 ((k:ℝ)/2)) :=
    Submodule.sum_mem _ (fun _ hi => early_local μ hL hr a f hi)
  have ht : 0 < (1+(k:ℝ))^d := by positivity
  rw [truncation_mean μ hL hr a hf ho x,mean_shell hμ hcf hL hr hk ho x hy,
    ← le_div_iff₀' ht]
  exact mean_bound hL _ _ ((h k).mono fun _ hX => (le_div_iff₀' ht).mpr hX)

end UniqueCFT.Report.Null
end
