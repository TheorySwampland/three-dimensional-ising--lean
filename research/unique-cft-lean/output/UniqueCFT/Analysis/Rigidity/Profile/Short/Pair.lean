module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Simultaneous derivative bounds up to a prescribed order and closure
of these bounds under evaluation of an operator-valued coefficient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set
open scoped ContDiff

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {b : ℕ}
    {S : Set (Config ι)} {i : ι} {F : Config (Option ι) → V} {y : Config (Option ι)}

theorem along_axis (hf : ContDiffAt ℝ ∞ F y) (j : Option ι × Fin 3) :
    ContDiffAt ℝ ∞ (fun t : ℝ => F (y+t • Pi.single j 1)) 0 := by
  have h : ContDiffAt ℝ ∞ F (y+(0:ℝ) • Pi.single j 1) := by
    simpa only [zero_smul,add_zero] using hf
  exact h.comp (0:ℝ) (by fun_prop)

theorem Bounds.all (h : Bounds b S i F) :
    ∃ Q : ℕ, ∀ p : ℕ, ∃ r D : ℝ, 0 < r ∧ 0 ≤ D ∧
      ∀ n (x : Config ι), x ∈ S → ∀ y : Config (Option ι),
      dist (drop y) x ≤ r → radius i y ≤ r → 1 ≤ (b:ℝ)^n*radius i y →
        ContDiffAt ℝ ∞ F y ∧ ∀ k ≤ p, ∀ j,
          ‖iteratedDeriv k (fun t : ℝ => F (y+t • Pi.single j 1)) 0‖ ≤
            (D*((b:ℝ)^n)^Q)*((radius i y)⁻¹)^k := by
  obtain ⟨Q,hQ⟩ := h
  refine ⟨Q,fun p => ?_⟩
  induction p with
  | zero =>
    obtain ⟨r,D,hr,hD,h₀⟩ := hQ 0
    refine ⟨r,D,hr,hD,?_⟩
    intro n x hx y ha hu hd
    obtain ⟨ht,hf⟩ := h₀ n x hx y ha hu hd
    refine ⟨ht,fun k hk j => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk,inv_pow,←div_eq_mul_inv]
    exact hf j
  | succ p ih =>
    obtain ⟨r,D,hr,hD,h₀⟩ := ih
    obtain ⟨s,E,hs,hE,h₁⟩ := hQ (p+1)
    refine ⟨min r s,max D E,lt_min hr hs,le_max_of_le_left hD,?_⟩
    intro n x hx y ha hu hd
    obtain ⟨ht,hf⟩ := h₀ n x hx y (le_min_iff.mp ha).1 (le_min_iff.mp hu).1 hd
    have hv := (h₁ n x hx y (le_min_iff.mp ha).2 (le_min_iff.mp hu).2 hd).2
    have hn : 0 ≤ radius i y := norm_nonneg _
    refine ⟨ht,fun k hk j => ?_⟩
    rcases hk.eq_or_lt with he|hl
    · subst k
      rw [inv_pow,←div_eq_mul_inv]
      exact (hv j).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
    exact (hf k (Nat.le_of_lt_succ hl) j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity))

theorem Bounds.pair {T : Config (Option ι) → W →L[ℝ] V} {G : Config (Option ι) → W}
    (ht : Bounds b S i T) (hg : Bounds b S i G) :
    Bounds b S i (fun y => T y (G y)) := by
  obtain ⟨Q,hQ⟩ := ht.all
  obtain ⟨R,hR⟩ := hg.all
  refine ⟨Q+R,fun p => ?_⟩
  obtain ⟨r,D,hr,hD,h₀⟩ := hQ p
  obtain ⟨s,E,hs,hE,h₁⟩ := hR p
  refine ⟨min r s,2^p*D*E,lt_min hr hs,by positivity,?_⟩
  intro n x hx y ha hu hd
  obtain ⟨hf,hF⟩ := h₀ n x hx y (le_min_iff.mp ha).1 (le_min_iff.mp hu).1 hd
  obtain ⟨hk,hG⟩ := h₁ n x hx y (le_min_iff.mp ha).2 (le_min_iff.mp hu).2 hd
  refine ⟨hf.clm_apply hk,fun j => ?_⟩
  have hn : 0 ≤ radius i y := norm_nonneg _
  refine (apply_bound (p := p)
    (by positivity : 0 ≤ D*((b:ℝ)^n)^Q) (by positivity : 0 ≤ E*((b:ℝ)^n)^R)
    (inv_nonneg.mpr hn) (along_axis hf j) (along_axis hk j)
    (fun k hk => hF k hk j) (fun k hk => hG k hk j)).trans_eq ?_
  rw [inv_pow,pow_add,div_eq_mul_inv]
  ring

end UniqueCFT.Rigidity.Profile.Short
end
