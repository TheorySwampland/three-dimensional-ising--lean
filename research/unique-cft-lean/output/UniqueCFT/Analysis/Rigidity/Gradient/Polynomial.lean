module

public import UniqueCFT.Analysis.Rigidity.Arc.Derivative
public import UniqueCFT.Analysis.Rigidity.Arc.Local
public import UniqueCFT.Analysis.Rigidity.Approx.OneVariable
public import UniqueCFT.Analysis.Rigidity.Approx.DerivativeRename
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! A chain rule at an arbitrary residue map. The map need not be
continuous in the maximal ideal topology. The polynomial extension
adds a single velocity, the derivative of the new coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open MvPowerSeries Arc Approx

variable {K σ : Type} [Field K] [Fintype σ] {n : ℕ}

def Formula (φ : MvPowerSeries σ ℂ →+* Jet K (n+1)) (v : σ → Jet K n)
    (f : MvPowerSeries σ ℂ) : Prop :=
  Jet.dot n (φ f) = ∑ i, Jet.project n (φ (pderiv i f)) * v i

namespace Formula

variable {φ : MvPowerSeries σ ℂ →+* Jet K (n+1)} {v : σ → Jet K n}
    {f g : MvPowerSeries σ ℂ}

theorem zero (φ : MvPowerSeries σ ℂ →+* Jet K (n+1)) (v : σ → Jet K n) :
    Formula φ v 0 := by
  simp [Formula]

theorem one (φ : MvPowerSeries σ ℂ →+* Jet K (n+1)) (v : σ → Jet K n) :
    Formula φ v 1 := by
  have hd : Jet.dot n (1 : Jet K (n+1)) = 0 := by
    simpa using Jet.dot_mk (F := K) n 1
  simp [Formula,hd]

theorem add (hf : Formula φ v f) (hg : Formula φ v g) : Formula φ v (f+g) := by
  unfold Formula at *
  simp only [map_add,hf,hg,add_mul,Finset.sum_add_distrib]

theorem mul (hf : Formula φ v f) (hg : Formula φ v g) : Formula φ v (f*g) := by
  unfold Formula at *
  rw [map_mul,Jet.dot_mul,hf,hg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,map_add,map_mul,map_mul]
  ring

theorem pow (hf : Formula φ v f) (m : ℕ) : Formula φ v (f^m) := by
  induction m with
  | zero => rw [pow_zero]; exact Formula.one _ _
  | succ m ih => rw [pow_succ]; exact ih.mul hf

theorem coordinate (i : σ) (h : v i = Jet.dot n (φ (X i))) : Formula φ v (X i) := by
  classical
  rw [Formula,Finset.sum_eq_single i]
  · rw [pderiv_X_self,map_one,map_one,one_mul,h]
  · intro j _ hji
    rw [pderiv_X_of_ne hji.symm,map_zero,map_zero,zero_mul]
  simp

theorem rename_some {ψ : MvPowerSeries (Option σ) ℂ →+* Jet K (n+1)}
    {u : Option σ → Jet K n}
    (h : Formula (ψ.comp (rename some).toRingHom) (fun i => u (some i)) f) :
    Formula ψ u (rename some f) := by
  rw [Formula,Fintype.sum_option,pderiv_none_rename,map_zero,map_zero,zero_mul,zero_add]
  simp only [pderiv_some_rename]
  exact h

theorem polynomial (ψ : MvPowerSeries (Option σ) ℂ →+* Jet K (n+1))
    (u : Option σ → Jet K n) (hu : u none = Jet.dot n (ψ (X none)))
    (h : ∀ f, Formula (ψ.comp (rename some).toRingHom) (fun i => u (some i)) f)
    (p : Polynomial (MvPowerSeries σ ℂ)) :
    Formula ψ u (fromPoly p) := by
  rw [fromPoly_eq_eval₂]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add]; exact hp.add hq
  | monomial n a =>
    rw [Polynomial.eval₂_monomial]
    exact (rename_some (u := u) (ψ := ψ) (h a)).mul
      ((coordinate none hu).pow n)

end Formula
end UniqueCFT.Rigidity.Gradient
end
