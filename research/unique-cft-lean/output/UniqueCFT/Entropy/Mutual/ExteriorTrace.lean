module

public import UniqueCFT.Entropy.Mutual.ExteriorCluster

/-! Polarization extends the remote effect limit to arbitrary tests.
The sole finite sum in the limiting argument is over the fixed local
pattern space, never over the growing exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix MeasureTheory Filter
open scoped Topology Matrix.Norms.L2Operator

theorem trace_blocks {A B : Type*} [Fintype A] [Fintype B]
    (ρ X : Matrix (A × B) (A × B) ℝ) :
    ((ρ * X).trace : ℂ) =
      ∑ x, ∑ y, post ρ ((block X y x).map Complex.ofReal) x y := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Complex.ofReal_sum, Complex.ofReal_mul, post_apply, block, Matrix.map_apply,
    Matrix.submatrix_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

namespace Separation

variable {I ι : Type*} [DecidableEq ι] {l : Filter I} {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {v b : I → Finset ι} {s : Finset ι}

theorem tendsto_contraction (h : Separation l ν μ v b) (hd : ∀ i, Disjoint s (b i))
    (T : ∀ i, Matrix (Pattern (b i)) (Pattern (b i)) ℂ) (hT : ∀ i, Contractive (T i))
    (x y : Pattern s) :
    Tendsto (fun i => post (finiteJoint (μ i) (v i) (hd i) -
      product (finiteJoint (μ i) (v i) (hd i))) (T i) x y) l (𝓝 0) := by
  have ha := h.tendsto_effect hd (fun i => effect (T i)) (fun i => (hT i).effect) x y
  have hb := h.tendsto_effect hd (fun i => effect (-(T i))) (fun i => (hT i).neg.effect) x y
  have hc := h.tendsto_effect hd (fun i => effect (Complex.I • T i))
    (fun i => (hT i).imaginary.effect) x y
  have hd' := h.tendsto_effect hd (fun i => effect (-(Complex.I • T i)))
    (fun i => (hT i).imaginary.neg.effect) x y
  have ht := (ha.sub hb).sub ((hc.sub hd').const_mul Complex.I)
  simp only [sub_zero, mul_zero] at ht
  apply ht.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only
  conv_rhs => rw [← reconstruct (T i)]
  simp only [map_sub, map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]

theorem tendsto_trace (h : Separation l ν μ v b) (hd : ∀ i, Disjoint s (b i))
    (X : ∀ i, Matrix (Pattern s × Pattern (b i)) (Pattern s × Pattern (b i)) ℝ)
    (hX : ∀ i, ‖X i‖ ≤ 1) :
    Tendsto (fun i => ((finiteJoint (μ i) (v i) (hd i) -
      product (finiteJoint (μ i) (v i) (hd i))) * X i).trace) l (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun x _ => tendsto_finsetSum Finset.univ fun y _ =>
    h.tendsto_contraction hd (fun i => (block (X i) y x).map Complex.ofReal)
      (fun i => block_contractive (hX i) y x) x y
  simp only [Finset.sum_const_zero, ← trace_blocks] at ht
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    Complex.continuous_re.continuousAt.tendsto.comp ht

end Separation
end UniqueCFT.Entropy.Mutual.Remote
end
