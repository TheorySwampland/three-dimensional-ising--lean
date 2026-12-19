module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Conservation.Tail
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Bracket.Map
public import StressTensor.Unitarity.Realization
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A primary tensor saturating the spin bound has zero divergence.
Differentiating the proper rotations identifies the abstract angular
generators on the primary space with the Cartesian action on its entries. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial StressTensor.Unitarity
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem primary_acts {n : ℕ} {d : ℝ} (T : Index n → prim hμ hcf.1 d)
    (hc : Covariant hμ (fun v => (T v).val)) : Acts (rotations hμ hcf d) T := by
  have hg {i j : Fin 3} (hij : i < j) (v : Index n) :
      Unitarity.J hμ hcf d i j (T v) = action i j T v := by
    apply (prim hμ hcf.1 d).subtype_injective
    refine Eq.trans ?_ (action_map (prim hμ hcf.1 d).subtype i j T v).symm
    have h := (J_deriv hμ hcf hij.ne (T v)).scomp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).div_const 2) (zero_div (2 : ℝ)).symm
    simp only [Function.comp_def, smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0),
      one_smul, hc i j hij] at h
    exact h.unique (rotate_deriv hij (fun u => (T u).val) v)
  exact ⟨hg (by decide : (0 : Fin 3) < 1), hg (by decide : (0 : Fin 3) < 2),
    hg (by decide : (1 : Fin 3) < 2)⟩

/-- Conservation in the first slot, for each choice of all other indices. -/
theorem divergence {n : ℕ} {T : Index (n+1) → Space μ}
    (hs : Symmetric T) (ht : Tracefree T) (hc : Covariant hμ T)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n : ℝ) + 2) (T v)) (w : Index n) :
    (∑ i, descendant hμ hcf.1 ((n : ℝ) + 2) (axis i) (T (Fin.cons i w))) = 0 := by
  let d := (n : ℝ) + 2
  let U : Index (n+1) → prim hμ hcf.1 d := fun v => ⟨T v, hp v⟩
  have hs' : Symmetric U := fun v σ => Subtype.ext (hs v σ)
  have ht' : Tracefree U := by
    intro v k l hkl
    apply (prim hμ hcf.1 d).subtype_injective
    rw [map_sum, map_zero]
    exact ht v k l hkl
  have hn := (primary_acts hμ hcf U hc).row_null hs' ht' w
  rw [Fin.sum_univ_three]
  exact (angular_null hμ hcf (rotations hμ hcf d) rfl rfl rfl
    (U (Fin.cons 0 w), U (Fin.cons 1 w), U (Fin.cons 2 w))).mp hn

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
