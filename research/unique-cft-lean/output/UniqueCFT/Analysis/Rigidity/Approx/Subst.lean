module

public import UniqueCFT.Analysis.Rigidity.Approx.SubstCoefficient
public import UniqueCFT.Analysis.Rigidity.Approx.Product
public import UniqueCFT.Analysis.Rigidity.Approx.Weight

/-! The absolute coefficient bounds are preserved by substitution.
Shrink the common target radius until every input series has bound
at most the source radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter
open scoped Topology Classical

variable {σ τ : Type} {f : MvPowerSeries σ ℂ} {g : MvPowerSeries τ ℂ}
    {b : σ → MvPowerSeries τ ℂ} {w : (τ →₀ ℕ) →+ ℕ} {r s C : ℝ}

theorem Bound.pow (h : Bound g w s C) (hs : 0 ≤ s) (n : ℕ) :
    Bound (g^n) w s (C^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Bound.one _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h hs

theorem Bound.prod {ι : Type*} (t : Finset ι) {G : ι → MvPowerSeries τ ℂ} {A : ι → ℝ}
    (h : ∀ i ∈ t, Bound (G i) w s (A i)) (hs : 0 ≤ s) :
    Bound (∏ i ∈ t, G i) w s (∏ i ∈ t, A i) := by
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact Bound.one _ _
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hs

theorem Bound.subst (h : Bound f Finsupp.degree r C) (ha : HasSubst b)
    (hb : ∀ i, Bound (b i) w s r) (hs : 0 ≤ s) : Bound (MvPowerSeries.subst b f) w s C := by
  refine h.subst_of_products ha (fun d => ?_) hs
  rw [Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum,Finsupp.prod]
  exact Bound.prod d.support (fun i _ => (hb i).pow hs (d i)) hs

theorem Conv.subst [Finite σ] (h : Conv f) (hb : ∀ i, Conv (b i))
    (hz : ∀ i, constantCoeff (b i) = 0) : Conv (MvPowerSeries.subst b f) := by
  obtain ⟨r,hr,C,h⟩ := h
  have ht : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, Bound (b i) Finsupp.degree s r :=
    eventually_all.mpr fun i => (hb i).eventually_small (hz i) hr
  obtain ⟨s,hb',hs⟩ := (ht.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  exact ⟨s,hs,C,h.subst (hasSubst_of_constantCoeff_zero hz) hb' hs.le⟩

end UniqueCFT.Rigidity.Approx
end
