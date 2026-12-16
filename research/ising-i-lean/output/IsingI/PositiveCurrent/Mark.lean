module

public import IsingI.PositiveCurrent.Differentiation

/-! Two and four insertions in a connected component.
Differentiating the rooted-component identity labels all remaining
insertions before assigning them to the component or its complement.
At zero field a lone insertion has zero weight. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

omit [DecidableEq E] in
theorem connMoment_zero_one (f : V → ℝ) : g.connMoment f 0 1 = 0 := by
  let e : (V → Bool) ≃ (V → Bool) :=
    { toFun := fun σ i => !(σ i)
      invFun := fun σ i => !(σ i)
      left_inv := fun σ => by ext; simp
      right_inv := fun σ => by ext; simp }
  have hY (D : Finset V) (σ : V → Bool) : fieldY D f (e σ) = -fieldY D f σ := by
    simp [e, fieldY, DSS.sgn_neg, Finset.sum_neg_distrib]
  have ha (i : E) (σ : V → Bool) : g.edgeActivity i (e σ) = g.edgeActivity i σ := by
    simp [e, edgeActivity, DSS.sgn_neg]
  funext D
  apply Finset.sum_eq_zero
  intro U _
  simp only [spinAvg, mul_zero, zero_mul, Real.exp_zero, mul_one, pow_one]
  suffices h : (∑ σ, (∏ i ∈ U, g.edgeActivity i σ) * fieldY D f σ) = 0 by
    rw [h, zero_div]
  have ht := e.sum_comp (fun σ => (∏ i ∈ U, g.edgeActivity i σ) * fieldY D f σ)
  simp only [ha, hY, mul_neg, Finset.sum_neg_distrib] at ht
  linarith only [ht]

omit [Fintype V] in
private theorem zero_conv (F : Finset V → ℝ) : conv 0 F = 0 := by
  funext D
  simp [conv]

omit [Fintype V] in
private theorem conv_zero (F : Finset V → ℝ) : conv F 0 = 0 := by
  rw [conv_comm, zero_conv]

omit [DecidableEq E] in
private theorem repMoment_two (f : V → ℝ)
    (hfirst : ∀ t, g.repMoment f t 1 = conv (g.connMoment f t 1) (g.repMoment f t 0))
    (h : ℝ) (D : Finset V) :
    g.repMoment f h 2 D =
      conv (g.connMoment f h 2) (g.repMoment f h 0) D +
      conv (g.connMoment f h 1) (g.repMoment f h 1) D := by
  have hd := g.repMoment_deriv f 1 D h
  simp_rw [hfirst] at hd
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
    (hd.unique (g.conv_conn_rep_deriv f 1 0 D h))

omit [DecidableEq E] in
private theorem repMoment_three (f : V → ℝ)
    (hfirst : ∀ t, g.repMoment f t 1 = conv (g.connMoment f t 1) (g.repMoment f t 0))
    (h : ℝ) (D : Finset V) :
    g.repMoment f h 3 D =
      conv (g.connMoment f h 3) (g.repMoment f h 0) D +
      2 * conv (g.connMoment f h 2) (g.repMoment f h 1) D +
      conv (g.connMoment f h 1) (g.repMoment f h 2) D := by
  have hd := g.repMoment_deriv f 2 D h
  simp_rw [g.repMoment_two f hfirst] at hd
  have he := hd.unique ((g.conv_conn_rep_deriv f 2 0 D h).add
    (g.conv_conn_rep_deriv f 1 1 D h))
  change 2 * g.repMoment f h 3 D = 2 * (conv (g.connMoment f h 3) (g.repMoment f h 0) D +
    conv (g.connMoment f h 2) (g.repMoment f h 1) D) +
    2 * (conv (g.connMoment f h 2) (g.repMoment f h 1) D +
      conv (g.connMoment f h 1) (g.repMoment f h 2) D) at he
  linarith only [he]

omit [DecidableEq E] in
/-- The three ways to choose the second label in the rooted component
contribute the factor three in the disconnected part of the fourth moment. -/
theorem componentIdentity_of_first (f : V → ℝ)
    (hfirst : ∀ t, g.repMoment f t 1 = conv (g.connMoment f t 1) (g.repMoment f t 0)) :
    g.ComponentIdentity f := by
  have h1 : g.repMoment f 0 1 = 0 := by rw [hfirst, g.connMoment_zero_one, zero_conv]
  refine ⟨hfirst, ?_, ?_⟩
  · funext D
    rw [g.repMoment_two f hfirst, h1, conv_zero, Pi.zero_apply, add_zero]
  · funext D
    have hd := g.repMoment_deriv f 3 D 0
    simp_rw [g.repMoment_three f hfirst] at hd
    have he := hd.unique (((g.conv_conn_rep_deriv f 3 0 D 0).add
      ((g.conv_conn_rep_deriv f 2 1 D 0).const_mul 2)).add
        (g.conv_conn_rep_deriv f 1 2 D 0))
    norm_num only [Nat.reduceAdd, h1, g.connMoment_zero_one, zero_conv, conv_zero,
      Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at he ⊢
    linarith only [he]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
