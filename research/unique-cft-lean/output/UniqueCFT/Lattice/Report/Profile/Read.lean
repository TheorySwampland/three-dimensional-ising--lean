module

public import UniqueCFT.Lattice.Report.Arc.Separation.Profile
public import UniqueCFT.Lattice.Report.Arc.Far.Control
public import UniqueCFT.Analysis.Rigidity.Profile.Annulus
import Mathlib.Tactic.Positivity

/-! Passing from the local seminorms of separated products to scalar
readings and then to the gap and extent of a lattice profile. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Arc.Separation Rigidity.Profile
open scoped TensorProduct Classical

variable {ι : Type*} {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H] {L : Local B Y →ₗ[B] Mark B H}

theorem read {s : Separation.Scale ι} {G : ι → Local B Y} (h : s.Rows G)
    (hL : let _ := localTopology Y; ScalarRead L) (l : Mark B H →ₗ[ℝ] ℝ) :
    s.Bound (fun i => l (L (G i))) := by
  let b := Module.finBasis ℝ B
  let R := fun j i => l (L (b j ⊗ₜ[ℝ] coefficient (b.coord j) (G i)))
  have he (j) : s.Bound (R j) := by
    obtain ⟨p,C,_,hc⟩ := gauge_bound_of_continuous (l := l.comp
      ((L.restrictScalars ℝ).comp (TensorProduct.mk ℝ B ↥(localized Y) (b j)))) (hL _ _)
    exact ((h (b.coord j) p).const_mul C).le (fun _ => hc _)
  refine (Separation.Scale.sum Finset.univ he).congr fun i => ?_
  simp only [R,← map_sum,reassemble]

variable [Fintype ι]

theorem scalar {s : Separation.Scale (Grid ι)} {g : Grid ι → ℝ} {δ : Gap ι}
    (h : s.Bound g) (he : ∀ z, s.extent z ≤ extent z)
    (hg : ∀ z, δ.val (realPoint z) ≤ s.gap z) :
    ∃ Q : ℕ, ∀ p, Control δ Q p g := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun p => ?_⟩
  obtain ⟨C,hC,hc⟩ := hQ p
  refine ⟨C,hC,fun z hz => ?_⟩
  have hr := zero_lt_one.trans_le hz
  rw [Real.norm_eq_abs,le_div_iff₀' (pow_pos hr _)]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le (hg z) _) (abs_nonneg _)).trans
    ((hc z).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (s.extent_pos z).le (he z) _) hC))

theorem scalar_pair {g : Site → ℝ} (h : spatial.Bound g) :
    ∃ Q : ℕ, ∀ p, Control (Rigidity.Profile.radial (Fin 3)) Q p g := by
  refine scalar h (fun z => ?_) (fun z => ?_)
  · rw [extent,real_norm]; exact le_rfl
  change ‖realPoint z‖ ≤ 1 + _
  rw [real_norm]
  exact le_add_of_nonneg_left zero_le_one

theorem scalar_many [DecidableEq ι] [Nontrivial ι] {g : Grid (ι × Fin 3) → ℝ}
    (h : (profile ι).Bound g) :
    ∃ Q : ℕ, ∀ p, Control (separation ι) Q p g :=
  scalar h (fun _ => le_rfl) (fun _ => le_add_of_nonneg_left zero_le_one)

end UniqueCFT.Report.Profile
end
