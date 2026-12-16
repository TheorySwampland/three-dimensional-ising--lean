module

public import UniqueCFT.Lattice.Contact.Trace
import Mathlib.Tactic.Ring

/-! Boundary-uniform control of a local test passes to any signed
exterior multiplier, including a change of the exterior field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact.Patch

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V W B : Type*} [Fintype V] [Fintype W]
    {J : V → V → ℝ} {L : W → W → ℝ} {K : B → B → ℝ}
    {S : Finset B} (e : Patch J K S) (d : Patch L K S)
    {F : (B → Bool) → ℝ} {G : (V → Bool) → ℝ} {A : ℝ}

theorem abs_pinned_le (η : ↥S → Bool) (G : (V → Bool) → ℝ) :
    |e.pinned η G| ≤ e.pinned η (fun σ => |G σ|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro σ _
  split
  · rw [abs_mul, abs_of_pos (mass_pos _ _ _)]
  · exact abs_zero.le

variable [Fintype B]

theorem sum_exterior_le (hG : e.Exterior G)
    (hF : ∀ η, |d.pinned η (fun τ => F (τ ∘ d.vertex))| ≤ A * d.pinned η (fun _ => 1)) :
    |∑ σ, mass J 0 σ * (G σ * F (σ ∘ e.vertex))| ≤ A * ∑ σ, mass J 0 σ * |G σ| := by
  rw [← e.sum_pinned (fun σ => G σ * F (σ ∘ e.vertex)),
    ← e.sum_pinned (fun σ => |G σ|), Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun η _ => ?_
  apply (mul_le_mul_iff_left₀ (d.pinned_pos η)).mp
  rw [← abs_of_pos (d.pinned_pos η), ← abs_mul, pinned_product e d hG,
    abs_mul, abs_of_pos (d.pinned_pos η)]
  exact (mul_le_mul (e.abs_pinned_le η G) (hF η) (abs_nonneg _)
    ((abs_nonneg _).trans (e.abs_pinned_le η G))).trans_eq (by ring)

omit [Fintype B] in
theorem exterior_tilt {h : V → ℝ} (hzero : ∀ i, i ∉ S → h (e.vertex i) = 0)
    (hG : e.Exterior G) :
    e.Exterior (fun σ => Real.exp (∑ v, h v * sgn (σ v)) * G σ) := by
  intro σ τ hout hr
  simp only [hG σ τ hout hr]
  congr 2
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : v ∈ Set.range e.vertex
  · obtain ⟨i, rfl⟩ := hv
    by_cases hi : i ∈ S
    · rw [show σ (e.vertex i) = τ (e.vertex i) from congrFun hr ⟨i, hi⟩]
    · rw [hzero i hi, zero_mul, zero_mul]
  · rw [hout _ hv]

/-- The signed multiplier and the real field may both use the same
boundary and exterior spins. Neither needs an a priori bound. -/
theorem average_exterior_le {h : V → ℝ} (hzero : ∀ i, i ∉ S → h (e.vertex i) = 0)
    (hG : e.Exterior G)
    (hF : ∀ η, |d.pinned η (fun τ => F (τ ∘ d.vertex))| ≤ A * d.pinned η (fun _ => 1)) :
    |average J h (fun σ => G σ * F (σ ∘ e.vertex))| ≤
      A * average J h (fun σ => |G σ|) := by
  have hb := e.sum_exterior_le d (e.exterior_tilt hzero hG) hF
  have hm (σ : V → Bool) : mass J h σ = mass J 0 σ * Real.exp (∑ v, h v * sgn (σ v)) := by
    simpa using mass_field_add J 0 h σ
  rw [average, average, abs_div, abs_of_pos (part_pos _ _), ← mul_div_assoc,
    div_le_div_iff_of_pos_right (part_pos _ _)]
  simpa only [hm, mul_assoc, abs_mul, abs_of_pos (Real.exp_pos _)] using hb

end UniqueCFT.Contact.Patch
end
