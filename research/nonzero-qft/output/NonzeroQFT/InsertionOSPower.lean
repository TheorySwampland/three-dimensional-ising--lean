module

public import NonzeroQFT.InsertionOSGrowth
public import NonzeroQFT.InsertionOSCombination
public import NonzeroQFT.InsertionAnalyticClosure
import NonzeroQFT.SpectralPacketOrbit

/-!
# Polynomial power estimates for the selected tangent

The chain row and fixed compact endpoint bounds give (A34) on every polynomial of
the selected field law. Its constant can depend on the polynomial and spacing.
The smearing radius and power do not enter that constant. At each positive smearing
radius the analytic-vector argument gives the self-adjoint closure of the insertion.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory OsterwalderSchraderAxiom
open scoped InnerProductSpace

/-- The squared norm bound (A34), with one spacing constant for every coordinate
mirror and all polynomial vectors. The exponent is twice the maximum monomial degree. -/
theorem exists_smear_pow_polynomial_bound {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : ℝ) (ht : 0 < t), ∃ B : ℝ,
      1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
      ∀ (i : Fin 3) (D : Datum μ (coordinateFieldMirror i)) (P : Word (coordinateFieldMirror i) →₀ ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ε : ℝ} (hε : 0 < ε) (hεt : ε < t/8) (N : ℕ),
      ‖(smear D ht hε hεt ^ N) (polynomial D P)‖ ^ 2 ≤
        K * (1 + (N : ℝ))^(2*P.support.sup List.length) * (B * Real.log (Real.exp 1 + N))^N := by
  classical
  obtain ⟨C, hC, hc⟩ := exists_smearControl hm hscale hp hIR
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨B, Q, hB, hBC, hQ, hctrl⟩ := hc t ht
  refine ⟨B, hB, hBC, fun i D P => ?_⟩
  have ha := isMesh_inverseScale hscale hp
  have hR := (coordinateFieldMirror i).tangent_mixedMoment_reflect ν.property ha.1 hm (n := 2)
  choose K hK hword using exists_smear_pow_word_norm_sq_le D ht hm ha.1 hR hB hQ (hctrl i)
  refine ⟨(P.support.card : ℝ) * ∑ u ∈ P.support, ‖P u‖^2 * K u,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun u _ => mul_nonneg (sq_nonneg _) (hK u)), ?_⟩
  intro ε hε hεt N
  have hlog : 0 ≤ Real.log (Real.exp 1 + N) := Real.log_nonneg
    ((Real.one_le_exp zero_le_one).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  simpa only [add_comm (1 : ℝ) (N : ℝ)] using polynomial_norm_sq_le_of_word D
    (smear D ht hε hεt ^ N) P (show 1 ≤ (N : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) N])
    (pow_nonneg (mul_nonneg (zero_le_one.trans hB) hlog) N) hK (fun u => hword u hε hεt N)

/-- Each positive-radius insertion of the selected critical law has a self-adjoint
closure in its polynomial OS Hilbert space. -/
theorem isSelfAdjoint_smear_closure {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν)
    {i : Fin 3} (D : Datum μ (coordinateFieldMirror i)) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hεt : ε < t/8) :
    IsSelfAdjoint (completionOperator (smear D ht hε hεt)).closure := by
  obtain ⟨_, _, h⟩ := exists_smear_pow_polynomial_bound hm hscale hp hIR
  obtain ⟨B, hB, _, hbound⟩ := h t ht
  let T := smear D ht hε hεt
  let A := completionOperator T
  let S := Set.range (fun P : Word (coordinateFieldMirror i) →₀ ℂ => (polynomial D P : Hilbert D))
  have hS : Dense (Submodule.span ℂ S : Set (Hilbert D)) :=
    (denseRange_polynomial D).mono Submodule.subset_span
  apply NonzeroQFT.insertion_isSelfAdjoint_closure_of_moment_bound
    (completionOperator_isFormalAdjoint (smear_isSymmetric D ht hε hεt)) hS
  rintro x ⟨P, rfl⟩
  let v (n : ℕ) : A.domain := ⟨((T ^ n) (polynomial D P) : Hilbert D),
    completionOperator_mem_domain T _⟩
  obtain ⟨K, _, hK⟩ := hbound i D P
  refine ⟨v, rfl, fun n => ?_, K, B, P.support.sup List.length, zero_le_one.trans hB, fun n => ?_⟩
  · dsimp only [v, A]
    rw [completionOperator_apply_coe, pow_succ', mul_apply_eq_comp]
  · dsimp only [v]
    rw [UniformSpace.Completion.norm_coe]
    exact hK hε hεt n

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
