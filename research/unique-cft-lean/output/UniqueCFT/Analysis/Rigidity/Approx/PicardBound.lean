module

public import UniqueCFT.Analysis.Rigidity.Approx.Picard
public import UniqueCFT.Analysis.Rigidity.Approx.Subst
import Mathlib.Tactic.Linarith

/-! Uniform absolute bounds on the formal iterates. A small radius
for the unknowns controls the nonlinear terms, then a second radius
controls the given centered input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Picard

open MvPowerSeries Filter
open scoped Topology

variable {σ τ : Type} [Finite σ] {A : σ → MvPowerSeries τ ℂ} {F : σ → MvPowerSeries σ ℂ}
    (ha : ∀ i, constantCoeff (A i) = 0)
    (hf : ∀ i d, Finsupp.degree d < 2 → coeff d (F i) = 0)
    {r s : ℝ}

include ha hf

theorem uniform_bound (hr : 0 < r) (hs : 0 < s)
    (hA : ∀ i, Bound (A i) Finsupp.degree s (r/2))
    (hF : ∀ i, Bound (F i) Finsupp.degree r (r/2)) (n : ℕ) (i : σ) :
    Bound (step A F n i) Finsupp.degree s r := by
  induction n generalizing i with
  | zero => rw [zero_step]; exact fun t => (hA i t).trans (half_le_self hr.le)
  | succ n ih =>
    have h := (hF i).subst (hasSubst_of_constantCoeff_zero (centered ha hf n)) ih hs.le
    rw [next_step]
    simpa only [add_halves] using (hA i).add h hs.le

theorem solution_bound (hr : 0 < r) (hs : 0 < s)
    (hA : ∀ i, Bound (A i) Finsupp.degree s (r/2))
    (hF : ∀ i, Bound (F i) Finsupp.degree r (r/2)) (i : σ) :
    Bound (solution A F i) Finsupp.degree s r := by
  intro t
  let n := t.sup Finsupp.degree + 1
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_))
    (uniform_bound ha hf hr hs hA hF n i t)
  intro d hd
  rw [stabilized ha hf n i d (Nat.lt_succ_of_le (Finset.le_sup hd))]

theorem solution_conv (hA : ∀ i, Conv (A i)) (hF : ∀ i, Conv (F i)) (i : σ) :
    Conv (solution A F i) := by
  have he : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, Bound (F j) Finsupp.degree r (r/2) := by
    apply eventually_all.mpr
    intro j
    obtain ⟨t,ht,C,h⟩ := hF j
    filter_upwards [h.eventually_power ht 1 (fun d hd => hf j d (Nat.lt_succ_of_le hd))
      (half_pos one_pos)] with r hr
    rwa [pow_one,one_div,inv_mul_eq_div] at hr
  obtain ⟨r,hb,hr⟩ := (he.and (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin)).exists
  have hu : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ j, Bound (A j) Finsupp.degree s (r/2) :=
    eventually_all.mpr fun j => (hA j).eventually_small (ha j) (half_pos hr)
  obtain ⟨s,hc,hs⟩ := (hu.and (show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin)).exists
  exact ⟨s,hs,r,solution_bound ha hf hr hs hc hb i⟩

end UniqueCFT.Rigidity.Approx.Picard
end
