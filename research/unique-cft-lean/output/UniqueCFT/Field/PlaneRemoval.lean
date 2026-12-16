module

public import UniqueCFT.Field.PlaneRemovalPacking
public import UniqueCFT.Field.PlaneRemovalTest
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compact field readings can be approximated from either side of the
time-zero plane together. The closed support never increases. No scaling
law, kernel regularity or independence across the strips is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory PlaneRemoval
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- A gap of radius 1/(4N) about time zero costs at most C/N in squared
norm. The constant is independent of the size of this gap. -/
theorem exists_plane_removal_cost (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N → ∃ g : RealTest,
      HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ tsupport ⇑f ∧
      (∀ x ∈ tsupport ⇑g, 1 / (N : ℝ) / 4 ≤ |x 0|) ∧
      (∫ σ, (σ g - σ f) ^ 2 ∂μ.toMeasure) ≤ C / N := by
  obtain ⟨F, G, hF, hfm, hG⟩ := exists_majorant f hf
  refine ⟨second μ G, second_nonneg μ G, ?_⟩
  intro N hN
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let δ := 1 / (N : ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  let b : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  obtain ⟨g, hc, hs, ha, he⟩ := exists_trim b f hf
  obtain ⟨u, hu⟩ := exists_restriction b F hF
  refine ⟨g, hc, hs, ha, ?_⟩
  have h₀ (x) := (abs_nonneg _).trans (hfm x)
  have h₁ : second μ (g - f) ≤ second μ u := by
    apply second_mono hμ
    intro x
    rw [he, hu]
    exact mul_le_mul_of_nonneg_left (hfm x) b.nonneg
  have h₂ : (N : ℝ) * second μ u ≤ second μ G := by
    apply strip_second hμ hd (by rw [show δ = 1 / (N : ℝ) from rfl, mul_one_div,
      div_self hn.ne'])
    · intro x
      rw [hu]
      exact mul_nonneg b.nonneg (h₀ x)
    · intro x hx
      by_contra! h
      have hb : b (x 0) = 0 := b.zero_of_le_dist (by
        rw [Real.dist_eq, sub_zero]
        exact h)
      exact hx (by rw [hu, hb, zero_mul])
    · intro v hv x
      rw [hu]
      exact (mul_le_of_le_one_left (h₀ _) b.le_one).trans (hG v hv x)
  have h₃ := h₁.trans ((le_div_iff₀' hn).mpr h₂)
  simpa only [second, map_sub] using h₃

/-- Compact tests avoiding the plane are dense in the L² norm of every
subsequential scaling limit, even inside each original closed support. -/
theorem exists_plane_removal (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : ℕ → RealTest, (∀ n, HasCompactSupport ⇑(g n) ∧ tsupport ⇑(g n) ⊆ tsupport ⇑f ∧
      ∀ x ∈ tsupport ⇑(g n), x 0 ≠ 0) ∧
      Tendsto (fun n => ∫ σ, (σ (g n) - σ f) ^ 2 ∂μ.toMeasure) atTop (𝓝 0) := by
  obtain ⟨C, _, h⟩ := exists_plane_removal_cost hμ f hf
  choose g hc hs ha he using fun n => h (n + 1) (Nat.succ_pos n)
  refine ⟨g, fun n => ⟨hc n, hs n, fun x hx => abs_pos.mp (lt_of_lt_of_le
    (by positivity) (ha n x hx))⟩, ?_⟩
  exact squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) he
    ((tendsto_const_div_atTop_nhds_zero_nat C).comp (tendsto_add_atTop_nat 1))

end UniqueCFT
end
