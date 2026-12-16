module

public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Trunc

/-! Every local map to a jet uses only finitely many coefficients.
Peeling off the terms divisible by each variable raised to the
length of the jet avoids a continuity hypothesis on the map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.Jet

open MvPowerSeries

variable {k σ : Type} [Field k] {n : ℕ}

theorem coordinate_nil (φ : MvPowerSeries σ k →ₐ[k] Jet k n) (hl : IsLocalHom φ)
    (i : σ) : φ (X i)^(n+1) = 0 := by
  apply constant_pow_zero
  by_contra h
  have hv := isUnit_of_map_unit φ (X i) (isUnit_iff.mpr h)
  exact (isUnit_constantCoeff _ hv).ne_zero (constantCoeff_X i)

private theorem peel (φ : MvPowerSeries σ k →ₐ[k] Jet k n) (hl : IsLocalHom φ)
    (s : Finset σ) (p : MvPowerSeries σ k)
    (hp : ∀ d : σ →₀ ℕ, (∀ i ∈ s, d i ≤ n) → coeff d p = 0) :
    φ p = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    rw [eq_zero_iff_forall_coeff_zero.mpr (fun d => hp d (by simp)),map_zero]
  | @insert i s _ ih =>
    let m := Finsupp.single i (n+1)
    let q : MvPowerSeries σ k := fun d => coeff (d + m) p
    have hq : φ (p - X i^(n+1)*q) = 0 := by
      apply ih
      intro d hd
      rw [map_sub,X_pow_eq,coeff_monomial_mul]
      by_cases hm : m ≤ d
      · rw [ite_eq_left hm,one_mul,sub_eq_zero]
        change coeff d p = coeff (d-m+m) p
        rw [tsub_add_cancel_of_le hm]
      have hi : d i ≤ n := Nat.le_of_not_gt fun h => hm (Finsupp.single_le_iff.mpr h)
      rw [ite_eq_right hm,sub_zero]
      apply hp d
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hi
      exact hd j hj
    rwa [map_sub,map_mul,map_pow,coordinate_nil φ hl,zero_mul,sub_zero] at hq

/-- The rectangular set of coefficients that suffice for jets of order n. -/
def box (σ : Type) [Finite σ] (n : ℕ) : Finset (σ →₀ ℕ) := by
  classical
  exact Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : σ => n))

theorem finite_reading [Fintype σ] (φ : MvPowerSeries σ k →ₐ[k] Jet k n)
    (hl : IsLocalHom φ) (p : MvPowerSeries σ k)
    (hp : ∀ d ∈ box σ n, coeff d p = 0) : φ p = 0 := by
  classical
  apply peel φ hl Finset.univ
  intro d hd
  exact hp d (Finset.mem_Iic.mpr (fun i => hd i (Finset.mem_univ i)))

end UniqueCFT.Rigidity.Arc.Jet
end
