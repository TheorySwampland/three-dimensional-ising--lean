module

public import NonzeroQFT.InsertionPointOperator
public import NonzeroQFT.AngularCutoffScale

/-!
# The real-word spectral error for consecutive angular cutoffs

Both truncations act on the same point word of the same coordinate insertion.
The threshold used for the dyadic sequence can dominate the thresholds of several
words, as required for the two real endpoints in the angular rectangle estimate.
-/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open NonzeroQFT OsterwalderSchraderAxiom Set

variable {μ : FieldLaw} {M : MomentDistribution} {K : CorrelationKernel}
  {i : Fin 3} {t : ℝ} {OS : Datum μ (coordinateFieldMirror i)}
  {hM : RepresentsFieldMoments μ M} {hK : HasMeasurableSeparatedDensity M K}
  {hc : ∀ n, ContinuousOn (K n) {x | Function.Injective x}} {ht : 0 < t}

/-- The bound (A36) for one fixed insertion and every separated real point word. -/
def PointInsertion.HasCutoffBound (A : PointInsertion OS hM hK hc ht)
    (B : ℝ) (q₀ : ℕ → ℝ → ℝ) : Prop :=
  ∀ (k : ℕ) (x : Config 2 k) (hx : ∀ j, 0 < x j i) (hxi : Function.Injective x)
    (r : ℝ), 0 < r → (∀ j, r ≤ x j i) → (∀ j l, j ≠ l → r ≤ dist (x j) (x l)) →
    ∀ R : ℝ, 0 ≤ R → q₀ k r ≤ R ^ 2 / B →
      ‖pointOrbit OS hM hK hc ht x hx hxi 1 -
        insertionSpectralCutoff A.selfAdjoint R (pointOrbit OS hM hK hc ht x hx hxi 0)‖ ≤
      Real.sqrt B * Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B)))

/-- Select the insertion and its cutoff bounds simultaneously for all point words. -/
theorem PointInsertionCutoffEstimate.exists_cutoffBound
    (hEstimate : PointInsertionCutoffEstimate hM hK hc) :
    ∃ (C : ℝ) (q₀ : ℕ → ℝ → ℝ), 0 < C ∧ (∀ k r, 0 < q₀ k r) ∧
      ∀ t : ℝ, ∀ ht : 0 < t, ∃ B : ℝ, 1 ≤ B ∧ B ≤ C * (1 + t⁻¹ ^ 3) ∧
        ∀ (i : Fin 3) (OS : Datum μ (coordinateFieldMirror i)),
          ∃ A : PointInsertion OS hM hK hc ht, A.HasCutoffBound B q₀ :=
  hEstimate

private theorem norm_sub_two_cutoffs_le {E : Type*} [NormedAddCommGroup E]
    {R B c : ℝ} {v1 uR u2R : E} (hR : 0 ≤ R) (hB : 0 < B) (hc : 0 ≤ c)
    (huR : ‖v1 - uR‖ ≤ Real.sqrt B * Real.exp (-c * Real.exp (R ^ 2 / (16 * B))))
    (hu2R : ‖v1 - u2R‖ ≤ Real.sqrt B * Real.exp (-c * Real.exp ((2 * R) ^ 2 / (16 * B)))) :
    ‖u2R - uR‖ ≤ 2 * Real.sqrt B * Real.exp (-c * Real.exp (R ^ 2 / (16 * B))) := by
  have hrad : R ^ 2 / (16 * B) ≤ (2 * R) ^ 2 / (16 * B) :=
    div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hR (by linarith) 2) (by positivity)
  have hmono :
      Real.sqrt B * Real.exp (-c * Real.exp ((2 * R) ^ 2 / (16 * B))) ≤
        Real.sqrt B * Real.exp (-c * Real.exp (R ^ 2 / (16 * B))) := by
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr hrad) (neg_nonpos.mpr hc)))
      (Real.sqrt_nonneg _)
  calc
    ‖u2R - uR‖ ≤ ‖v1 - u2R‖ + ‖v1 - uR‖ := by
      simpa only [dist_eq_norm, norm_sub_rev u2R v1] using dist_triangle u2R v1 uR
    _ ≤ _ := by linarith [hu2R.trans hmono]

/-- On a single real point word, the difference of the two bounded spectral
cutoffs costs at most twice the tail bound at the smaller radius. -/
theorem PointInsertion.HasCutoffBound.norm_sub_double
    {A : PointInsertion OS hM hK hc ht} {B : ℝ} {q₀ : ℕ → ℝ → ℝ}
    (h : A.HasCutoffBound B q₀) (hB : 0 < B) {k : ℕ} {x : Config 2 k} {w : Hilbert OS}
    (hw : IsPointWord OS x w) {r : ℝ} (hr : 0 < r) (htime : ∀ a, r ≤ x a i)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (x a) (x b)) {R : ℝ} (hR : 0 ≤ R)
    (hq : q₀ k r ≤ R ^ 2 / B) :
    ‖(insertionSpectralCutoff A.selfAdjoint (2 * R) - insertionSpectralCutoff A.selfAdjoint R) w‖ ≤
      (2 * Real.sqrt B) * Real.exp (-(Real.log 2 / 2) * Real.exp (R ^ 2 / (16 * B))) := by
  have hx (a : Fin k) := hr.trans_le (htime a)
  have hxi : Function.Injective x := by
    intro a b heq
    by_contra hab
    have hdist := hsep a b hab
    rw [heq, dist_self] at hdist
    exact hr.not_ge hdist
  rw [sub_apply, hw.eq (isPointWord_pointOrbit_zero OS hM hK hc ht x hx hxi) hx]
  have bound := h k x hx hxi r hr htime hsep
  have hq' : q₀ k r ≤ (2 * R) ^ 2 / B := hq.trans <|
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg R]) hB.le
  exact norm_sub_two_cutoffs_le hR hB (by positivity) (bound R hR hq)
    (bound (2 * R) (by positivity) hq')

/-- Consecutive calibrated radii satisfy the real-edge input to (A46). The
common threshold `q` may be increased to accommodate other real words. -/
theorem PointInsertion.HasCutoffBound.norm_sub_dyadic
    {A : PointInsertion OS hM hK hc ht} {B : ℝ} {q₀ : ℕ → ℝ → ℝ}
    (h : A.HasCutoffBound B q₀) (hB : 0 < B) {k : ℕ} {x : Config 2 k} {w : Hilbert OS}
    (hw : IsPointWord OS x w) {r : ℝ} (hr : 0 < r) (htime : ∀ a, r ≤ x a i)
    (hsep : ∀ a b, a ≠ b → r ≤ dist (x a) (x b)) {q : ℝ} (hq : q₀ k r ≤ q) (j : ℕ) :
    let R := angularCutoffRadius q (Real.log 2 / 2) B
    ‖(insertionSpectralCutoff A.selfAdjoint (R (j + 1)) - insertionSpectralCutoff A.selfAdjoint (R j)) w‖ ≤
      (2 * Real.sqrt B) * Real.exp (-(Real.log 2 / 2) * Real.exp (R j ^ 2 / (16 * B))) := by
  dsimp only
  rw [angularCutoffRadius_succ]
  exact h.norm_sub_double hB hw hr htime hsep
    ((Real.sqrt_nonneg _).trans (angularCutoffRadius_ge_sqrt _ _ hB.le j))
    (hq.trans (angularCutoffRadius_ratio_ge _ _ hB j))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
