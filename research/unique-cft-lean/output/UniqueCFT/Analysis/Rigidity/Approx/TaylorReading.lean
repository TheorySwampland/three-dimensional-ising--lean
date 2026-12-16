module

public import UniqueCFT.Analysis.Rigidity.Approx.Taylor
public import UniqueCFT.Analysis.Rigidity.Arc.Reading

/-! The value of a multivariate Taylor series in a local algebra
of finite order. The formula uses all ordered derivatives with the
same factorial convention as the tensor Taylor evaluation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [Algebra ℝ R]
    (φ : MvPowerSeries σ ℝ →ₐ[ℝ] R) {N : ℕ}
    (h : maximalIdeal (MvPowerSeries σ ℝ)^(N+1) ≤ RingHom.ker φ.toRingHom)

include h in
theorem taylor_read (P : FormalMultilinearSeries ℝ (σ → ℝ) ℝ) :
    φ (taylor P) = ∑ n ∈ Finset.range (N+1), ∑ w : Fin n → σ,
      algebraMap ℝ R (P n (letter w)) * ∏ i, φ (X (w i)) := by
  rw [Arc.read_sum φ h]
  exact Finset.sum_congr rfl fun n _ => sum_taylor P (fun i => φ (X i)) _ fun d => by
    simp [Finsupp.degree_eq_sum]

include h in
theorem taylor_series_read (f : (σ → ℝ) → ℝ) :
    φ (taylor (series f)) = ∑ n ∈ Finset.range (N+1), ∑ w : Fin n → σ,
      algebraMap ℝ R (iteratedFDeriv ℝ n f 0 (fun i => Pi.single (w i) 1) / n.factorial) *
        ∏ i, φ (X (w i)) := by
  simp only [taylor_read φ h,series_letter]

end UniqueCFT.Rigidity.Approx
end
