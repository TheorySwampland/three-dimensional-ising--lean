module

public import StressTensor.IsingIII.Covariance.Template.Block.Basic
import StressTensor.IsingIII.Fluctuation.Packing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Packing a positive density of separated blocks with any fixed lattice radius. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Activity

open Filter QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

private def spread (R : ℕ) : Site ↪ Site where
  toFun x i := ((R : ℤ) + 1) * x i
  inj' := by
    intro x y h
    funext i
    have he : ((R : ℤ) + 1) * x i = ((R : ℤ) + 1) * y i := congrFun h i
    exact mul_left_cancel₀ (by positivity) he

private theorem spread_apart (R : ℕ) {x y : Site} (h : ∃ i, 4 < |x i - y i|) :
    Block.apart R (spread R x) (spread R y) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨i, ?_⟩
  change 4 * (R : ℤ) + 4 < |((R : ℤ) + 1) * x i - ((R : ℤ) + 1) * y i|
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < R + 1),
    show 4 * (R : ℤ) + 4 = ((R : ℤ) + 1) * 4 by ring]
  exact mul_lt_mul_of_pos_left hi (by positivity)

private theorem spread_point (R : ℕ) (a : ℝ) (x : Site) :
    latticePoint a (spread R x) = latticePoint (((R : ℝ) + 1) * a) x := by
  funext i
  change a * ((((R : ℤ) + 1) * x i : ℤ) : ℝ) = ((R : ℝ) + 1) * a * (x i : ℝ)
  push_cast
  ring

/-- Dilating the basic packing changes only the density constant.
All centers still lie in the prescribed physical ball. -/
theorem packing (R : ℕ) (p : Point 2) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site,
      D / a ^ 3 ≤ (s.card : ℝ) ∧
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → Block.apart R x y) ∧
      ∀ x ∈ s, ‖latticePoint a x - p‖ < ρ := by
  obtain ⟨C, hC, hp⟩ := Fluctuation.packing p hρ
  have ht : Tendsto (fun a => ((R : ℝ) + 1) * a) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Set.Ioi (0 : ℝ)) (tendsto_id (x := 𝓝 (0 : ℝ)))).const_mul ((R : ℝ) + 1)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact mul_pos (by positivity) ha
  refine ⟨C / ((R : ℝ) + 1) ^ 3, by positivity, ?_⟩
  filter_upwards [ht.eventually hp] with a ha
  obtain ⟨t, ht', hsep, hball⟩ := ha
  refine ⟨t.map (spread R), ?_, ?_, ?_⟩
  · rw [Finset.card_map, div_div, ← mul_pow]
    exact ht'
  · intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact spread_apart R (hsep u hu v hv (fun e => hxy (congrArg (spread R) e)))
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    rw [spread_point]
    exact hball u hu

end StressTensor.IsingIII.Covariance.Template.Activity
end
