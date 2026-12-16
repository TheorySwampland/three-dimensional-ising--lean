module

public import UniqueCFT.Conformal.Radial.EvenLimit
public import UniqueCFT.Conformal.Radial.EvenMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonzero centered radial mode has an exact exponential matrix
coefficient. Comparing it with the lattice mixing estimate excludes
spin-even energy one and spin-even inversion-odd energy two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open Coupling MeasureTheory Filter Signed QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) {x : Space μ}
    {hs : IsScaleCovariant μ Δ}

private theorem squeeze_rate {u N C A : ℝ} (hd : d < u)
    (h : ∀ᶠ t : ℝ in atTop, exp (-t*d)*N ≤ C * (exp (-t)/(1/4)) ^ u * A * A) :
    N ≤ 0 := by
  let K := C / ((1/4:ℝ)^u) * A * A
  have he : Tendsto (fun t : ℝ => exp (-((u-d)*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hd))
  have hz := he.mul_const K
  rw [zero_mul] at hz
  apply ge_of_tendsto hz
  filter_upwards [h] with t ht
  apply le_of_mul_le_mul_left _ (exp_pos (-t*d))
  refine ht.trans_eq ?_
  rw [← mul_assoc (exp (-t*d)),← Real.exp_add,
    show -t*d + -((u-d)*t) = -t*u by ring,
    Real.div_rpow (exp_pos _).le (by norm_num),← Real.exp_mul]
  unfold K
  ring

theorem Mode.parity_gap (hw : Mode hs d x) (he : Even hμ x)
    (hz : (∫ ω, x.val ω ∂μ.toMeasure) = 0) (j : ℝ)
    (hj : j = 0 ∨ (j = 1 ∧ InversionOdd hμ x)) (hd : 1 < 2*Δ → d < 2*Δ+j) :
    x = 0 := by
  obtain ⟨b,C,_,_,hΔ,h⟩ := Gap.exists_lp_bound hμ hs
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul b
  rw [mul_zero] at ht
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm (squeeze_rate (C := C) (A := size μ.toMeasure x.val) (hd hΔ) ?_)
    (sq_nonneg _)
  filter_upwards [eventually_ge_atTop (0:ℝ),
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with t ht₀ hsep
  have hi := move_inside hs (below_inside μ x.property) t
  rw [mul_one] at hi
  have hf : spinLp hμ x.val = x.val := congrArg Subtype.val (show spin hμ x = x from he)
  have he' : spinLp hμ (move hs t x.val) = move hs t x.val := by rw [spinLp_move,hf]
  have hj' : j = 0 ∨ (j = 1 ∧ invertLp hμ (move hs t x.val) = -move hs t x.val) := by
    rcases hj with h₀|⟨h₁,ho⟩
    · exact .inl h₀
    have hg : invertLp hμ x.val = -x.val := congrArg Subtype.val (show invert hμ x = -x from ho)
    exact .inr ⟨h₁,by rw [invertLp_move,hg,map_neg]⟩
  have hp := h (exp_pos _) hsep hi (below_outside μ x.property) he' j hj'
  rw [Pair,cov,integral_product,hz,mul_zero,sub_zero,size_move,← S_inner,
    hw t ht₀,sphere_smul_left,real_inner_self_eq_norm_sq] at hp
  exact (le_abs_self _).trans hp

theorem Mode.even_zero (hw : Mode hs d x) (hd : 0 < d) (hd' : d ≤ 1)
    (he : Even hμ x) : x = 0 :=
  hw.parity_gap hμ he (hw.mean_zero hd) 0 (.inl rfl) (fun h => by linarith only [hd',h])

theorem Mode.even_odd_zero (hw : Mode hs d x) (hd : d ≤ 2)
    (he : Even hμ x) (ho : InversionOdd hμ x) : x = 0 :=
  hw.parity_gap hμ he ho.mean_zero 1 (.inr ⟨rfl,ho⟩) (fun h => by linarith only [hd,h])

end UniqueCFT.Radial
end
