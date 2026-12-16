module

public import UniqueCFT.Conformal.Pressure.Orbit.Coordinate
public import UniqueCFT.Conformal.Pressure.Orbit.Extract
import Mathlib.Tactic.Linarith

/-! A common compression principle for the left algebra and the
commutant. Each trial contributes one off-diagonal entry and its
adjoint. The two penalties can only decrease under this compression. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.Orbit

open PulseWord.Algebra PulseWord.Algebra.Amplification PulseWord.Algebra.FiniteChain
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem inner_slot (i j : Fin 2) (x : H) (v : Pair H) :
    ⟪slot i j x,v⟫_ℂ = ⟪x,v i j⟫_ℂ := by
  rw [slot_apply,inner_put_left,inner_put_left]

omit [CompleteSpace H] in
theorem slot_coord (i j : Fin 2) (x : H) : slot i j x i j = x := by
  rw [slot_apply,put_apply,ite_eq_left rfl,put_apply,ite_eq_left rfl]

private theorem expect_norm (x : H) (a : H →L[ℂ] H) :
    (expect x (star a * a)).re = ‖a x‖ ^ 2 := by
  rw [expect_star_mul]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem expect_norm_star (x : H) (a : H →L[ℂ] H) :
    (expect x (a * star a)).re = ‖star a x‖ ^ 2 := by
  simpa only [star_star] using expect_norm x (star a)

theorem trial_score (A : VonNeumannAlgebra (Pair H)) (M : VonNeumannAlgebra H)
    (Ω ψ : H) (i j : Fin 2) {t : ℝ} (ht : 0 < t)
    (hc : ∀ X ∈ A, ∃ a ∈ M, X (source Ω ψ) i j = a ψ ∧
      star X (source Ω ψ) j i = star a Ω)
    (hl : ∀ a ∈ M, ∃ X ∈ A, X (source Ω ψ) = slot i j (a ψ) ∧
      star X (source Ω ψ) = slot j i (star a Ω)) :
    (⨆ X : ↥A, 2 * (inner ℂ (slot i j ψ) (X.val (source Ω ψ))).re -
      (t * ‖X.val (source Ω ψ)‖ ^ 2 + ‖star X.val (source Ω ψ)‖ ^ 2)) =
    FiniteChain.score M (expect ψ) (expect Ω) t := by
  have hA : Nonempty A := ⟨⟨0,zero_mem A⟩⟩
  have hM : Nonempty M := ⟨⟨0,zero_mem M⟩⟩
  let f := fun X : ↥A => 2 * (inner ℂ (slot i j ψ) (X.val (source Ω ψ))).re -
    (t * ‖X.val (source Ω ψ)‖ ^ 2 + ‖star X.val (source Ω ψ)‖ ^ 2)
  let g := fun a : ↥M => 2 * (inner ℂ ψ (a.val ψ)).re -
    (t * ‖a.val ψ‖ ^ 2 + ‖star a.val Ω‖ ^ 2)
  have hb : BddAbove (Set.range f) := by
    let v := slot i j ψ
    refine ⟨‖v‖^2/t, ?_⟩
    rintro _ ⟨X,rfl⟩
    let y := X.val (source Ω ψ)
    let z := star X.val (source Ω ψ)
    change 2 * (inner ℂ v y).re - (t * ‖y‖^2 + ‖z‖^2) ≤ _
    have h₁ := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) v y)
    rw [le_div_iff₀ ht]
    nlinarith only [sq_nonneg (‖v‖ - t * ‖y‖),mul_le_mul_of_nonneg_left h₁ ht.le,
      mul_nonneg ht.le (sq_nonneg ‖z‖)]
  have hsub : Set.range g ⊆ Set.range f := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨X,hX,h₁,h₂⟩ := hl _ a.property
    refine ⟨⟨X,hX⟩,?_⟩
    simp only [f,g,h₁,h₂,inner_slot,slot_coord,norm_slot]
  have hg := hb.mono hsub
  rw [FiniteChain.score]
  simp only [expect_norm,expect_norm_star]
  change (⨆ X, f X) = ⨆ a, g a
  refine le_antisymm (ciSup_le fun X => ?_) (ciSup_le fun a => ?_)
  · obtain ⟨a,ha,h₁,h₂⟩ := hc X.val X.property
    apply le_ciSup_of_le hg (⟨a,ha⟩ : ↥M)
    have hnorm (w : Pair H) (k l : Fin 2) : ‖w k l‖ ^ 2 ≤ ‖w‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((PiLp.norm_apply_le (w k) l).trans
        (PiLp.norm_apply_le w k)) _
    simp only [f,g,inner_slot,h₁]
    exact sub_le_sub le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (h₁ ▸ hnorm (X.val (source Ω ψ)) i j) ht.le)
      (h₂ ▸ hnorm (star X.val (source Ω ψ)) j i))
  · obtain ⟨X,hX⟩ := hsub (Set.mem_range_self a)
    rw [← hX]
    exact le_ciSup hb _

theorem left_score (M : VonNeumannAlgebra H) (Ω ψ : H) {t : ℝ} (ht : 0 < t) :
    (⨆ X : ↥(algebra 2 M), 2 * (inner ℂ (slot 0 1 ψ) (X.val (source Ω ψ))).re -
      (t*‖X.val (source Ω ψ)‖^2 + ‖star X.val (source Ω ψ)‖^2)) =
    FiniteChain.score M (expect ψ) (expect Ω) t := by
  apply trial_score _ _ Ω ψ 0 1 ht (fun _ hx => left_extract Ω ψ hx)
  intro a ha
  refine ⟨diag (Fin 2) (diag (Fin 2) a) * left 0 1,
    mul_mem (le_join_left _ _ (diag_mem _ (diag_mem _ ha))) (left_mem M 0 1),?_,?_⟩
  · rw [mul_apply_eq_comp,left_one,slot_apply,diag_put,diag_put,slot_apply]
  · have hcomm : left (1 : Fin 2) 0 * diag (Fin 2) (diag (Fin 2) (star a)) =
        diag (Fin 2) (diag (Fin 2) (star a)) * left 1 0 := matrixUnit_commute _ _ _
    rw [star_mul,star_left,← diag_star,← diag_star,hcomm,mul_apply_eq_comp,
      left_zero,slot_apply,diag_put,diag_put,slot_apply]

theorem right_score (M : VonNeumannAlgebra H) (Ω ψ : H) {t : ℝ} (ht : 0 < t) :
    (⨆ X : ↥(algebra 2 M).commutant, 2 * (inner ℂ (slot 1 0 ψ) (X.val (source Ω ψ))).re -
      (t*‖X.val (source Ω ψ)‖^2 + ‖star X.val (source Ω ψ)‖^2)) =
    FiniteChain.score M.commutant (expect ψ) (expect Ω) t := by
  apply trial_score _ _ Ω ψ 1 0 ht (fun _ hx => right_extract Ω ψ hx)
  intro a ha
  have hi : Apart M M.commutant := by rw [Apart,VonNeumannAlgebra.commutant_commutant]
  refine ⟨diag (Fin 2) (diag (Fin 2) a) * right 0 1,
    mul_mem ((ampli_apart (Fin 2) (lift_apart _ hi)).symm (diag_mem _ (diag_mem _ ha)))
      (right_mem M 0 1),?_,?_⟩
  · rw [mul_apply_eq_comp,right_one,slot_apply,diag_put,diag_put,slot_apply]
  · have hcomm : right (1 : Fin 2) 0 * diag (Fin 2) (diag (Fin 2) (star a)) =
        diag (Fin 2) (diag (Fin 2) (star a)) * right 1 0 := by
      rw [right,← diag_mul,← diag_mul,matrixUnit_commute]
    rw [star_mul,star_right,← diag_star,← diag_star,hcomm,mul_apply_eq_comp,
      right_zero,slot_apply,diag_put,diag_put,slot_apply]

end UniqueCFT.Entropy.Pressure.Orbit
end
