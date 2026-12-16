module

public import UniqueCFT.Lattice.Mirror.Cover.Predict

/-! The prediction of an exterior test may be replaced by a bounded
test on the inner boundary. The scalar factor is expressed in terms
of the first absolute moment of the original exterior test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack

theorem normalize_abs_le {a B : ℝ} (h : |a| ≤ B) :
    |a / B| ≤ 1 ∧ B * (a / B) = a := by
  rcases (abs_nonneg a).trans h |>.eq_or_lt with hB | hB
  · have ha := abs_nonpos_iff.mp (h.trans_eq hB.symm)
    simp [ha]
  · rw [abs_div, abs_of_pos hB]
    exact ⟨(div_le_one hB).mpr h, mul_div_cancel₀ _ hB.ne'⟩

theorem exists_outer_prediction (ν : CriticalState) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ (D : Finset Site) (o : Site) (r R : ℕ), 0 < r → b * r ≤ R →
      ∀ H : (↥D → Bool) → ℝ, SpinLocal (outside D o R) H →
      ∃ G : (↥D → Bool) → ℝ, SpinLocal (surface D o r) G ∧ (∀ σ, |G σ| ≤ 1) ∧
      ∀ F : (↥D → Bool) → ℝ, SpinLocal (inside D o r) F →
        DSS.average (coupling (graph D)) 0 (fun σ => F σ * H σ) =
        2 * DSS.average (coupling (graph D)) 0 (fun τ => |H τ|) *
          DSS.average (coupling (graph D)) 0 (fun σ => F σ * G σ) := by
  obtain ⟨b, hb, h⟩ := exists_outer_project ν
  refine ⟨b, hb, ?_⟩
  intro D o r R hr hR H hH
  let J := coupling (graph D)
  let B := 2 * DSS.average J 0 (fun τ => |H τ|)
  let P := project J (surface D o r) H
  let G := fun σ => P σ / B
  have hp (σ) : |G σ| ≤ 1 ∧ B * G σ = P σ :=
    normalize_abs_le (h D o r R hr hR H hH σ)
  have hl : SpinLocal (surface D o r) G := by
    intro σ τ he
    exact congrArg (· / B) (project_local J (surface D o r) H σ τ he)
  refine ⟨G, hl, fun σ => (hp σ).1, ?_⟩
  intro F hF
  have hrR := (Nat.le_mul_of_pos_left r (by omega : 0 < b)).trans hR
  rw [outer_project_pair hrR hF hH]
  change DSS.average J 0 (fun σ => F σ * P σ) = B * DSS.average J 0 (fun σ => F σ * G σ)
  unfold DSS.average
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm B, mul_left_comm B, (hp σ).2]

end UniqueCFT.Mixing
end
