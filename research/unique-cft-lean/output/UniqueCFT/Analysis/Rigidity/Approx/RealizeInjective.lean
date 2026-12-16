module

public import UniqueCFT.Analysis.Rigidity.Approx.RealizePartial
import Mathlib.Tactic.Positivity

/-! Each coefficient is recoverable from the germ by successive
coordinate derivatives and division by the successive multiplicities.
Thus no nonzero convergent series disappears under real evaluation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Filter
open scoped Topology

variable {σ : Type} [Fintype σ] {f g : MvPowerSeries σ ℂ}

/-- A coefficient can be read from a representative by an operation
depending only on its germ at the origin. -/
theorem coefficient_reading (d : σ →₀ ℕ) :
    ∃ L : ((σ → ℝ) → ℂ) → ℂ, (∀ u v, u =ᶠ[𝓝 0] v → L u = L v) ∧
      ∀ f : MvPowerSeries σ ℂ, Conv f → L (eval f) = coeff d f := by
  classical
  generalize he : d.degree = n
  induction n generalizing d with
  | zero =>
    obtain rfl := (Finsupp.degree_eq_zero_iff d).mp he
    exact ⟨fun u => u 0,fun _ _ h => h.eq_of_nhds,fun f _ =>
      by dsimp only; rw [eval_zero,coeff_zero_eq_constantCoeff]⟩
  | succ n ih =>
    have hd : d ≠ 0 := fun h => by rw [h,map_zero] at he; exact Nat.succ_ne_zero _ he.symm
    obtain ⟨i,hi⟩ := Finsupp.ne_iff.mp hd
    rw [Finsupp.zero_apply] at hi
    let e := d-Finsupp.single i 1
    have ht : e+Finsupp.single i 1 = d := tsub_add_cancel_of_le
      (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
    have hn : e.degree = n := by
      rw [← ht,map_add,Finsupp.degree_single] at he
      exact Nat.succ.inj he
    obtain ⟨L,hL,hm⟩ := ih e hn
    refine ⟨fun u => L (fun x => fderiv ℝ u x (Pi.single i 1)) / ((e i:ℂ)+1),?_,?_⟩
    · intro u v huv
      have hh := huv.fderiv (𝕜 := ℝ)
      exact congrArg (· / ((e i:ℂ)+1)) (hL _ _ (hh.mono fun _ h => congrArg (fun P : (σ → ℝ) →L[ℝ] ℂ => P (Pi.single i 1)) h))
    intro f hf
    dsimp only
    rw [← hL _ _ (hf.eval_pderiv i),hm _ (hf.pderiv i),coeff_pderiv,ht]
    apply mul_div_cancel_right₀
    exact_mod_cast (Nat.succ_ne_zero (e i))

theorem Conv.eval_injective (hf : Conv f) (hg : Conv g) (he : eval f =ᶠ[𝓝 0] eval g) :
    f = g := by
  ext d
  obtain ⟨L,hL,hm⟩ := coefficient_reading d
  exact (hm f hf).symm.trans ((hL _ _ he).trans (hm g hg))

theorem realize_injective (σ : Type) [Fintype σ] : Function.Injective (realize σ) := by
  intro f g h
  rw [realize_eq,realize_eq] at h
  exact Subtype.ext (Conv.eval_injective f.property g.property (Germ.coe_eq.mp h))

end UniqueCFT.Rigidity.Approx
end
