module

public import NonzeroQFT.InsertionOSPointBound
public import NonzeroQFT.InsertionOSPower
public import NonzeroQFT.InsertionSpectrumTail

/-!
# The spectral cutoff of the smeared insertion

The estimate (A36) holds for the Hilbert space of the selected field law and the
actual coordinate insertion. Its threshold is uniform in the spacing, smearing
radius, and endpoint centers at fixed word length and endpoint separation.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open OsterwalderSchraderAxiom

variable {ν : CriticalState} {scale : ℕ → ℕ} {μ : FieldLaw}

/-- The bounded spectral cutoff of the closure of the smeared midpoint insertion. -/
def smearSpectralCutoff (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν)
    {i : Fin 3} (OS : Datum μ (coordinateFieldMirror i)) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) (hεt : ε < t / 8) (R : ℝ) : Hilbert OS →L[ℂ] Hilbert OS :=
  NonzeroQFT.insertionSpectralCutoff (isSelfAdjoint_smear_closure hm hscale hp hIR OS ht hε hεt) R

/-- The spectral cutoff error (A36), uniformly over coordinate mirrors, smearing
radii and bump profiles with separated endpoint centers. -/
theorem exists_smear_spectralCutoff_tail
    (hm : ProbeMomentsConverge ν.val selectionProbe (inverseScale scale) μ)
    (hscale : StrictMono scale) (hp : ∀ j, 0 < scale j) (hIR : SelectionSlidingInfrared ν) :
    ∃ (C : ℝ) (q₀ : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < q₀ k r) ∧
      ∀ (t : ℝ) (ht : 0 < t), ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
      ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)) (u : Word (coordinateFieldMirror i))
        (p : Fin u.length → Point 2) (r η ε : ℝ), 0 < r →
        η ≤ r / 4 → (∀ j, IsUnitBumpAt (u.get j).val (p j) η) →
        (∀ j, r ≤ p j i) → (∀ j k, j ≠ k → r ≤ dist (p j) (p k)) →
        ∀ (hε : 0 < ε) (hεt : ε < t / 8) (R : ℝ), 0 ≤ R → q₀ u.length r ≤ R ^ 2 / B →
        ‖(smear OS ht hε hεt (word OS u) : Hilbert OS) -
          smearSpectralCutoff hm hscale hp hIR OS ht hε hεt R (word OS u : Hilbert OS)‖ ≤
          Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B))) := by
  obtain ⟨C, D, hC, _, hbound⟩ := exists_smear_pow_word_bound hm hscale hp hIR
  choose q₀ hq₀ htail using fun k r => NonzeroQFT.insertionSpectralCutoff_tail (D k r) k
  refine ⟨C, q₀, hC, hq₀, fun t ht => ?_⟩
  obtain ⟨B, hB, hBt, hpower⟩ := hbound t ht
  refine ⟨B, hB, hBt, fun i OS u p r η ε hr hη hu htime hpair hε hεt R hR hq => ?_⟩
  let T := smear OS ht hε hεt
  let A := completionOperator T
  let v (n : ℕ) : Hilbert OS := ((T ^ n) (word OS u) : State OS)
  have hgraph (n : ℕ) : (v n, v (n + 1)) ∈ A.closure.graph := by
    apply LinearPMap.le_graph_of_le A.le_closure
    change (v n, v (n + 1)) ∈ A.graph
    refine A.mem_graph_iff.mpr ⟨⟨v n, completionOperator_mem_domain T _⟩, rfl, ?_⟩
    dsimp only [A, v]
    rw [completionOperator_apply_coe, pow_succ', mul_apply_eq_comp]
  have hmoment (n : ℕ) : ‖v n‖ ^ 2 ≤
      D u.length r * (1 + (n : ℝ)) ^ (2 * u.length) * (B * Real.log (Real.exp 1 + n)) ^ n := by
    dsimp only [v]
    rw [UniformSpace.Completion.norm_coe, add_comm (1 : ℝ)]
    exact hpower i OS u p r η ε hr hη hu htime hpair hε hεt n
  have hA : IsSelfAdjoint A.closure := isSelfAdjoint_smear_closure hm hscale hp hIR OS ht hε hεt
  have hv₀ : v 0 = (word OS u : Hilbert OS) := by simp [v]
  have hv₁ : v 1 = (T (word OS u) : Hilbert OS) := by simp [v]
  simpa only [hv₀, hv₁, T, A, smearSpectralCutoff] using
    htail u.length r A.closure hA v hgraph B R (zero_lt_one.trans_le hB) hR hq hmoment

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
end
