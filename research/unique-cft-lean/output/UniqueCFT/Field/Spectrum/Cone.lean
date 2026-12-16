module

public import UniqueCFT.Field.GNS.Time

/-! Translation of a tail of a word changes exactly one of the successive
differences. Its pairing with positive momenta has nonnegative sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped InnerProductSpace

variable {d n : ℕ}

theorem square_eq (x : Point d) :
    square x = -(x 0)^2 + ∑ j : Fin d, (x j.succ)^2 := by
  simp [square, metric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, sq]

theorem future_pair {x y : Point d} (hx : x ∈ closedFutureCone d)
    (hy : y ∈ closedFutureCone d) : 0 ≤ ∑ i, x i * y i := by
  have hsp {z : Point d} (hz : z ∈ closedFutureCone d) :
      (∑ j : Fin d, (z j.succ)^2) ≤ (z 0)^2 := by
    have h := hz.2
    rw [square_eq] at h
    linarith
  have h := (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin d => x i.succ) (fun i => y i.succ)).trans
      (mul_le_mul (hsp hx) (hsp hy) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  rw [Fin.sum_univ_succ]
  nlinarith only [h, mul_nonneg hx.1 hy.1]

/-- The impulse at the gap between the two words. -/
def jump (i : Fin n) (e : Point d) : Config d n := fun j => if j = i then e else 0

theorem jump_pair (i : Fin n) {e : Point d} (he : e ∈ closedFutureCone d)
    (q : Config d n) (hq : ∀ j, q j ∈ closedFutureCone d) :
    0 ≤ ⟪fourierCoordinates d n (jump i e), fourierCoordinates d n q⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  change 0 ≤ ∑ j, ∑ k, ⟪jump i e j k, q j k⟫_ℝ
  rw [Finset.sum_eq_single i]
  · simpa only [jump, ite_true, Real.inner_apply] using future_pair he (hq i)
  · intro j _ hji
    simp [jump, hji]
  · simp

theorem integrateBasepoint_shift (i : Fin n) (a : Point d) (f : Test d (n+1))
    (ξ : Config d n) :
    integrateBasepoint (SchwartzMap.compSubConstCLM ℝ (tailShift (i.val+1) a) f) ξ =
      integrateBasepoint f (ξ - jump i a) := by
  unfold integrateBasepoint
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [SchwartzMap.compSubConstCLM_apply]
  apply congrArg f
  funext k μ
  let j : Fin k.val → Fin n := fun v => ⟨v.val, by omega⟩
  have hj : (∑ v : Fin k.val, jump i a (j v) μ) = tailShift (n := n+1) (i.val+1) a k μ := by
    by_cases h : k.val < i.val + 1
    · rw [Finset.sum_eq_zero]
      · simp [tailShift, h]
      · intro v _
        have hne : j v ≠ i := by simp only [j, ne_eq, Fin.ext_iff]; omega
        simp [jump, hne]
    · let v : Fin k.val := ⟨i.val, by omega⟩
      rw [Finset.sum_eq_single v]
      · have hvi : j v = i := Fin.ext rfl
        simp [jump, hvi, tailShift, h]
      · intro u _ huv
        have hne : j u ≠ i := by
          intro he
          exact huv (Fin.ext (congrArg (@Fin.val n) he))
        simp [jump, hne]
      · simp
  change x μ + (∑ v, ξ (j v) μ) - tailShift (n := n+1) (i.val+1) a k μ =
    x μ + ∑ v, (ξ (j v) μ - jump i a (j v) μ)
  rw [Finset.sum_sub_distrib, hj, add_sub_assoc]

end UniqueCFT.GNS.Spectrum
end
