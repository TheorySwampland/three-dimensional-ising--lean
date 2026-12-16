module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitProjectionRow
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projecting onto the edge vector gives a reference depending
only on the original tension. Summing the errors involves no
dependence on the number of edges or the number of packets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped RealInnerProductSpace

variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype J] {M l : ℝ} {d : E} {q : J → E} {c : J → ℝ}

def projectionLoss (d : E) (q : J → E) (c : J → ℝ) :=
  log_loss (fun j => ⟪q j,d⟫) (fun j => max (-⟪q j,d⟫) 0) c
    (∑ j, ‖d‖ * ‖q j‖)

theorem projection_cut (hq : ∑ j, q j = l • d) (hl : 0 ≤ l)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1)
    (hz : ∀ j, c j = 0 → ‖d‖ * ‖q j‖ = 0) (hM : 0 < M) :
    l * ‖d‖^2 * log ((l * ‖d‖)/M) - 2*(∑ j, ‖d‖ * ‖q j‖) - projectionLoss d q c ≤
      ∑ j, ⟪q j,d⟫ * log (‖q j‖/(c j*M)) := by
  by_cases hd : d = 0
  · simp [hd,projectionLoss,log_loss]
  have hp := norm_pos_iff.mpr hd
  have hg (j) : |⟪q j,d⟫| ≤ ‖d‖ * ‖q j‖ := by
    rw [mul_comm]
    exact abs_real_inner_le_norm _ _
  have he : (∑ j, ⟪q j,d⟫) = l * ‖d‖^2 := by
    rw [←sum_inner,hq,real_inner_smul_left,real_inner_self_eq_norm_sq]
  have hw : 0 ≤ ∑ j, ⟪q j,d⟫ := he.symm ▸ mul_nonneg hl (sq_nonneg _)
  have hr := projection_row hg hc hs hz hw (mul_pos hM hp)
  have hh : l*‖d‖^2/(M*‖d‖) = (l*‖d‖)/M := by field_simp
  have hj (j) : ‖d‖*‖q j‖/(c j*(M*‖d‖)) = ‖q j‖/(c j*M) := by
    rw [←mul_assoc,mul_comm _ ‖d‖,mul_div_mul_left _ _ hp.ne']
  simpa only [he,hh,hj,projectionLoss] using hr

theorem projection_total (s : Finset ℕ) {Q : ℕ → J → E} {D : ℕ → E} {L : ℕ → ℝ}
    (hq : ∀ i ∈ s, ∑ j, Q i j = L i • D i) (hl : ∀ i ∈ s, 0 ≤ L i)
    (hc : ∀ j, 0 ≤ c j) (hs : ∑ j, c j = 1)
    (hz : ∀ j, c j = 0 → ∀ i ∈ s, ‖D i‖ * ‖Q i j‖ = 0) (hM : 0 < M) :
    (∑ i ∈ s, L i * ‖D i‖^2 * log ((L i * ‖D i‖)/M)) -
      2*(∑ j, ∑ i ∈ s, ‖D i‖ * ‖Q i j‖) - (∑ i ∈ s, projectionLoss (D i) (Q i) c) ≤
      ∑ j, ∑ i ∈ s, ⟪Q i j,D i⟫ * log (‖Q i j‖/(c j*M)) := by
  have h := sum_le_sum (s := s) fun i hi =>
    projection_cut (hq i hi) (hl i hi) hc hs (fun j h => hz j h i hi) hM
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,sum_comm (s := s) (t := univ),
    sum_comm (s := s) (t := univ)] at h
  exact h

end UniqueCFT.Rigidity.Velocity.Circuit
end
