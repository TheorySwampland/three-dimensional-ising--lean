module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-! A sample in a bounded sign condition can be chosen among the
zeros and stationary values of the product. Maximize its signed
value on the compact weak sign condition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Set Filter Polynomial SignType
open scoped Topology Classical

variable {ι : Type} [Fintype ι]

private theorem poly_continuous (p : ℝ[X]) : Continuous (fun t => p.eval t) :=
  continuous_iff_continuousAt.mpr fun t => (p.hasDerivAt t).continuousAt

theorem cell_sample (p : ι → ℝ[X]) (k : ι → SignType) {r : ℝ}
    (hguard : ∃ i, k i = -1 ∧ p i = X^2 - C (r^2))
    (h : ∃ t : ℝ, ∀ i, sign ((p i).eval t) = k i) :
    ∃ t : ℝ, ((∏ i, p i) * derivative (∏ i, p i)).eval t = 0 ∧
      ∀ i, sign ((p i).eval t) = k i := by
  obtain ⟨t,ht⟩ := h
  let P := ∏ i, p i
  by_cases he : P.eval t = 0
  · exact ⟨t,by rw [eval_mul,he,zero_mul],ht⟩
  let S : Set ℝ := ⋂ i, {u | 0 ≤ (p i).eval t * (p i).eval u}
  have hs : IsClosed S := isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_const.mul (poly_continuous (p i)))
  have hm : t ∈ S := mem_iInter.mpr fun i => mul_self_nonneg ((p i).eval t)
  have hb : S ⊆ Icc (-|r|) |r| := by
    obtain ⟨i,hi,hp⟩ := hguard
    have hne := sign_eq_neg_one_iff.mp ((ht i).trans hi)
    intro u hu
    have hu' : (p i).eval u ≤ 0 :=
      nonpos_of_mul_nonneg_right (mem_iInter.mp hu i) hne
    rw [hp,eval_sub,eval_pow,eval_X,eval_C,sub_nonpos] at hu'
    exact abs_le.mp (sq_le_sq.mp hu')
  have hc := isCompact_Icc.of_isClosed_subset hs hb
  have hcont : Continuous (fun u => P.eval u * P.eval t) := (poly_continuous P).mul continuous_const
  obtain ⟨u,hu,hmax⟩ := hc.exists_isMaxOn ⟨t,hm⟩ hcont.continuousOn
  have hu' : P.eval u ≠ 0 :=
    left_ne_zero_of_mul (lt_of_lt_of_le (mul_self_pos.mpr he) (hmax hm)).ne'
  have hn (i) : 0 < (p i).eval t * (p i).eval u := by
    apply lt_of_le_of_ne (mem_iInter.mp hu i)
    refine Ne.symm (mul_ne_zero ?_ ?_)
    · exact fun hi => he (by unfold P; rw [eval_prod,
        Finset.prod_eq_zero (Finset.mem_univ i) hi])
    exact fun hi => hu' (by unfold P; rw [eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) hi])
  have hs' : S ∈ 𝓝 u := by
    apply iInter_mem.mpr
    intro i
    exact (continuous_const.mul (poly_continuous (p i))).continuousAt.eventually
      (Ici_mem_nhds (hn i))
  have hz := (hmax.isLocalMax hs').hasDerivAt_eq_zero ((P.hasDerivAt u).mul_const (P.eval t))
  have hz' := (mul_eq_zero.mp hz).resolve_right he
  refine ⟨u,?_,?_⟩
  · rw [eval_mul,hz',mul_zero]
  intro i
  rw [← ht i]
  rcases mul_pos_iff.mp (hn i) with h|h
  · rw [sign_pos h.1,sign_pos h.2]
  rw [sign_neg h.1,sign_neg h.2]

end UniqueCFT.Rigidity.Curve
end
