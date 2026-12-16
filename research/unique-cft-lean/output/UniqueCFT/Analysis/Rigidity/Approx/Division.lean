module

public import UniqueCFT.Analysis.Rigidity.Approx.DivisionAxis
public import UniqueCFT.Analysis.Rigidity.Approx.DivisionBound
public import UniqueCFT.Analysis.Rigidity.Approx.Preparation
import Mathlib.Tactic.Ring

/-! Convergent Weierstrass division. The formal division theorem
provides the algebraic decomposition. The quotient estimate applies
to every such decomposition with a remainder of degree below n. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter Set
open scoped Topology

variable {σ : Type} [Finite σ] {f g q p : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem Conv.quotient (hf : Conv f) (hg : Conv g)
    (hc : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0)
    (he : f=q*g+p) (hp : ∀ i, coeff (i+Finsupp.single none n) p=0) :
    Conv q ∧ Conv p := by
  let c := coeff (Finsupp.single none n) g
  have hh : 0 < ‖c‖/2 := half_pos (norm_pos_iff.mpr hc)
  obtain ⟨A,ha⟩ := hf.weighted n
  have ht := (hg.excess n).weighted_small n (excess_zero hl) hh
  have hi : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioc (0:ℝ) 1 := Ioc_mem_nhdsGT one_pos
  obtain ⟨r,hr,hf',he'⟩ := (hi.and (ha.and ht)).exists
  have hq := Bound.division hr.1 hc hf' he'
    (show ‖c‖/2*r^n ≤ ‖c‖*r^n/2 by exact le_of_eq (by ring))
    (fun i hi => excess_zero hl i hi.le) (quotient_identity he hp)
  have hq' := hq.unweight hr.1 hr.2
  refine ⟨hq',?_⟩
  rw [show p = f-q*g by rw [he,add_sub_cancel_left]]
  exact hf.sub (hq'.mul hg)

theorem Conv.division (hf : Conv f) (hg : Conv g)
    (hc : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ q p, Conv q ∧ Conv p ∧ f=q*g+p ∧
      ∀ i : Option σ →₀ ℕ, coeff (i+Finsupp.single none n) p=0 := by
  obtain ⟨q,p,he,hp⟩ := Approx.division f hc hl
  obtain ⟨hq,hr⟩ := hf.quotient hg hc hl he hp
  exact ⟨q,p,hq,hr,he,hp⟩

end UniqueCFT.Rigidity.Approx
end
