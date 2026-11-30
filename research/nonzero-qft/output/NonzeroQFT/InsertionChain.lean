module

public import NonzeroQFT.InsertionWick
public import NonzeroQFT.InsertionPairing

/-! The Wick chain moment for the continuum field, with the row and endpoint
estimates kept in the normalization of (A34) and (A35). -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- A uniform covariance bound on endpoint edges and a logarithmic bound on
each chain row give (A34) directly for the actual mixed field moment. The map
`chain` records the ordering of the reflected and unreflected insertions.
The majorizing smearings may depend on the entire configuration. -/
theorem ProbeMomentsConverge.abs_chain_moment_le {ν : CriticalState}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw} (hm : ProbeMomentsConverge ν.val p a μ)
    (ha : ∀ j, 0 < a j) (N k : ℕ) (f F : Fin (N+k) × Fin 2 → RealTest)
    (hcomp : ∀ i, HasCompactSupport (F i)) (habs : ∀ i x, |f i x| ≤ F i x)
    (chain : Fin (2*N) ↪ Fin (N+k) × Fin 2) {B L : ℝ} (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hrow : ∀ i, 1 + (∑ j ∈ Finset.univ.erase i,
      ∫ ω, ω (F (chain i)) * ω (F (chain j)) ∂μ.toMeasure) ≤ B * Real.log (Real.exp 1 + N))
    (hedge : ∀ i, i ∉ Set.range chain → ∀ j ≠ i, (∫ ω, ω (F i) * ω (F j) ∂μ.toMeasure) ≤ L) :
    |∫ ω, ∏ i, ω (f i) ∂μ.toMeasure| ≤
      (2 * ((k : ℝ)+1) * max 1 L)^(2*k) * ((N : ℝ)+1)^(2*k) *
        (B * Real.log (Real.exp 1 + N))^N := by
  classical
  let S := Finset.univ.map chain
  let q (i j : Fin (N+k) × Fin 2) := ∫ ω, ω (F i) * ω (F j) ∂μ.toMeasure
  let K := B * Real.log (Real.exp 1 + N) - 1
  have hlog : 1 ≤ Real.log (Real.exp 1 + N) := by
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _)
      (le_add_of_nonneg_right (Nat.cast_nonneg N)))
  have hK : 0 ≤ K := sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hB hlog)
  have hstar (i j) : q i j = q j i := integral_congr_ae (.of_forall fun ω => mul_comm _ _)
  have hq (i j) : 0 ≤ q i j := hm.integral_mul_nonneg ha (F i) (F j) (hcomp i) (hcomp j)
    (fun x => (abs_nonneg _).trans (habs i x)) (fun x => (abs_nonneg _).trans (habs j x))
  have hsum (i) (hi : i ∈ S) : ∑ j ∈ S.erase i, q i j ≤ K := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hi
    rw [show S = Finset.univ.map chain from rfl, ← Finset.map_erase, Finset.sum_map]
    have hr := hrow i
    dsimp [K, q]
    linarith
  have he (i) (hi : i ∉ S) (j) (hji : j ≠ i) : q i j ≤ L :=
    hedge i (fun ⟨v, hv⟩ => hi (Finset.mem_map.mpr ⟨v, Finset.mem_univ _, hv⟩)) j hji
  apply (hm.abs_integral_prod_le_wick ha (N+k) f F hcomp habs).trans
  have hb := wickSum_le_chain_rows_endpoint (N := N) (k := k) q S (by simp [S])
    hK hL hstar hq hsum he
  simpa only [K, add_sub_cancel, wickSum, q] using hb

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
