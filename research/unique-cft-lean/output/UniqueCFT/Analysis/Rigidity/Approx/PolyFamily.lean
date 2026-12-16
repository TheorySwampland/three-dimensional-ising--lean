module

public import UniqueCFT.Analysis.Rigidity.Approx.PolyApproximation
public import UniqueCFT.Analysis.Rigidity.Approx.Divisible
import Mathlib.Tactic.Choose

/-! The input series may be arbitrary formal coordinates. Replace
them by their finite polynomial remainders modulo a high enough
power of the common divisor before approximating the coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ δ ι : Type} [Finite σ] [Finite δ] [Finite ι]
    {A : Polynomial (MvPowerSeries σ ℂ)} {W : δ → MvPowerSeries (Option σ) ℂ}

theorem poly_family (ih : Approximation σ) (hA : A.IsDistinguishedAt (maximalIdeal _))
    (hp : 0 < A.natDegree) (hW : ∀ k, constantCoeff (W k) = 0)
    (g : ι → MvPowerSeries δ ℂ) (e t : ι → ℕ) (hg : ∀ i, Conv (g i))
    (hd : ∀ i, (fromPoly A)^(e i) ∣ (X none)^(t i) * subst W (g i)) (N : ℕ) :
    ∃ a : MvPowerSeries (Option σ) ℂ, ∃ p : δ → MvPowerSeries (Option σ) ℂ,
      Conv a ∧ (∀ k, Conv (p k)) ∧ constantCoeff a = 0 ∧ (∀ k, constantCoeff (p k) = 0) ∧
      Same N a (fromPoly A) ∧ (∀ k, Same N (p k) (W k)) ∧
      ∀ i, a^(e i) ∣ (X none)^(t i) * subst p (g i) := by
  obtain ⟨B,hB⟩ := (Set.finite_range e).bddAbove
  let M := N+B+1
  have hm : 0 < M := Nat.succ_pos _
  have hN : N ≤ M := by unfold M; omega
  have hE (i : ι) : e i ≤ M := (hB (Set.mem_range_self i)).trans (by unfold M; omega)
  have hz : constantCoeff (fromPoly A) = 0 := by
    rw [Universal.at_zero]
    exact (maximal_iff _).mp (hA.mem hp)
  have hz' : constantCoeff ((fromPoly A)^M) = 0 := by rw [map_pow,hz,zero_pow hm.ne']
  choose q P hq hD hP using fun k => division_pow hA rfl hp hm (hW k)
  have he (k : δ) : (fromPoly A)^M ∣ fromPoly (P k) - W k := by
    rw [hq k,add_comm,← sub_sub,sub_self,zero_sub]
    exact dvd_neg.mpr (dvd_mul_left _ _)
  have hdiv (i : ι) : (fromPoly A)^(e i) ∣ (X none)^(t i) *
      subst (fun k => fromPoly (P k)) (g i) := by
    have hh := (pow_dvd_pow (fromPoly A) (hE i)).trans (subst_dvd (g i) hW hz' he)
    have ht := dvd_mul_of_dvd_right hh ((X none)^(t i))
    rw [mul_sub] at ht
    simpa only [sub_add_cancel] using dvd_add ht (hd i)
  obtain ⟨a,p,hc,hpc,ha,hz'',hs,ht,hri⟩ := poly_approximation ih hA rfl hp hD hP
    g e t hg hdiv N
  exact ⟨a,p,hc,hpc,ha,hz'',hs,fun k => (ht k).trans (Same.of_dvd hz
    ((pow_dvd_pow _ hN).trans (he k))),hri⟩

end UniqueCFT.Rigidity.Approx
end
