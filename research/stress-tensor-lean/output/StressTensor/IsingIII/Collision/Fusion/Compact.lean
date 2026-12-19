module

public import StressTensor.IsingIII.Collision.Fusion.Geometry
import StressTensor.Sampling
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compact sets of displacements and separated exterior pairs give
uniform bounds on both the distance and the normalizing factor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Fusion

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {S : Set Space}

/-- The background seen by a magnetic pair with no existing stress insertions. -/
def background (x : Space) : Point 2 × Config 2 0 × Config 2 2 × (Fin 0 → Tensor) :=
  (x 0, Fin.elim0, ![x 2, x 3], Fin.elim0)

theorem compact_background (hc : IsCompact S) : IsCompact (background '' S) := by
  have hy : Continuous (fun x : Space => (![x 2, x 3] : Config 2 2)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 2
    · exact continuous_apply 3
  exact hc.image ((continuous_apply 0).prodMk
    (continuous_const.prodMk (hy.prodMk continuous_const)))

theorem separated_background (hs : S ⊆ region) :
    ∀ p x y A, (p, x, y, A) ∈ background '' S → IsSeparated (Fin.cons p x) y := by
  rintro p x y A ⟨w, hw, he⟩
  simp only [background, Prod.mk.injEq] at he
  rcases he with ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, h₁, h₂, h₃⟩ := hs hw
  have hp : (Fin.cons (w 0) Fin.elim0 : Config 2 1) = ![w 0] := by
    funext i
    fin_cases i
    rfl
  rw [hp]
  exact separated_triple h₁ h₂ h₃

theorem radius_bound (hc : IsCompact S) (hs : S ⊆ region) (d : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, radius (x 1) ^ d ≤ M := by
  have hr : Continuous (fun x : Space => radius (x 1)) := by
    unfold radius
    fun_prop
  have hp : ContinuousOn (fun x : Space => radius (x 1) ^ d) S :=
    hr.continuousOn.rpow_const fun x hx => .inl (UniqueCFT.radius_pos_of_ne _ (hs hx).1).ne'
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hp
  refine ⟨max 1 M, lt_max_of_lt_left zero_lt_one, fun x hx => ?_⟩
  exact (le_abs_self _).trans ((hM x hx).trans (le_max_right ..))

/-- A common bound in the full pair distance remains uniform when
expressed in terms of the small parameter and the local displacement. -/
theorem at_full_distance (hc : IsCompact S) (hs : S ⊆ region)
    {P : ℝ → Prop} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), P r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ S, P (2 * t * radius (x 1)) := by
  obtain ⟨M, hM, hb⟩ := radius_bound hc hs 1
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  change 0 < δ at hδ
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / (2 * M) by positivity)] with t ht x hx
  have hr := UniqueCFT.radius_pos_of_ne _ (hs hx).1
  have hu := hb x hx
  rw [Real.rpow_one] at hu
  obtain ⟨ht, ht'⟩ := ht
  refine hd ⟨by positivity, ?_⟩
  have he := (lt_div_iff₀ (by positivity : 0 < 2 * M)).mp ht'
  exact (mul_le_mul_of_nonneg_left hu (mul_pos zero_lt_two ht).le).trans_lt
    (by linarith only [he])

end StressTensor.IsingIII.Collision.Fusion
end
