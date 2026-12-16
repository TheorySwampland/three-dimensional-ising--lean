module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitAxisScalar

/-! Simultaneous coordinate bounds and the acute angle inequality for
paths whose charges are axial away from a bounded list of exceptions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Type} [Fintype R]

private theorem axes_bound (B : OrthonormalBasis R ℝ E) (x : E) :
    ‖x‖ ≤ ∑ r, |⟪B r,x⟫| := by
  conv_lhs => rw [← B.sum_repr' x]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_smul,B.orthonormal.1,mul_one,Real.norm_eq_abs]

theorem axis_bound (B : OrthonormalBasis R ℝ E) {J : Type*} [Fintype J]
    (x : J → E) (y : E) (h : ∀ r, ∑ j, |⟪B r,x j⟫| ≤ |⟪B r,y⟫|) :
    (∑ j, ‖x j‖) ≤ Fintype.card R * ‖y‖ := by
  refine (sum_le_sum (s := univ) fun j _ => axes_bound B (x j)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (g := fun _ => ‖y‖) fun r _ => (h r).trans ?_).trans_eq ?_
  · exact (abs_real_inner_le_norm _ _).trans_eq (by rw [B.orthonormal.1,one_mul])
  rw [sum_const,card_univ,nsmul_eq_mul]

theorem axis_split (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Type) [Fintype R] (q : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type} [Fintype ι] (z : ι → ℕ) (v : ι → E)
      (B : OrthonormalBasis R ℝ E) (σ : ι → R) (a : Fin q → ι),
      net v 1 = 0 → (∀ r i, ⟪B r,v i⟫ ≠ 0 → r = σ i ∨ i ∈ Set.range a) →
      ∃ (m : ℕ) (w : Fin m → ι → ℝ),
        (∀ j i, 0 ≤ w j i) ∧ (∀ i, ∑ j, w j i = 1) ∧ (∀ j, size (w j) ≤ N) ∧
        (∀ j, net v (w j) = 0) ∧
        (∀ k, (∑ j, ‖flow z v (w j) k‖) ≤ Fintype.card R * ‖flow z v 1 k‖) ∧
        (∀ j k, 0 ≤ ⟪flow z v (w j) k,flow z v 1 k⟫) ∧
        ∀ r k, ∑ j, |⟪B r,flow z v (w j) k⟫| ≤ |⟪B r,flow z v 1 k⟫| := by
  obtain ⟨N,hN⟩ := axis_scalar R q
  refine ⟨N,?_⟩
  intro ι _ z v B σ a hn he
  let L (r : R) := (innerSL ℝ (B r)).toLinearMap
  have hz (r) : net (L r ∘ v) 1 = 0 := by rw [net_map,hn,map_zero]
  obtain ⟨m,w,hw,hs,hc,hn',ht⟩ := hN z (fun r => L r ∘ v) σ a hz he
  have hf (r k) : ∑ j, |⟪B r,flow z v (w j) k⟫| ≤ |⟪B r,flow z v 1 k⟫| := by
    have h := ht r k
    simp only [flow_map] at h
    exact h
  refine ⟨m,w,hw,hs,hc,?_,fun k => axis_bound B _ _ (fun r => hf r k),?_,hf⟩
  · intro j
    have h (r) : ⟪B r,net v (w j)⟫ = 0 := (net_map (L r) v (w j)).symm.trans (hn' r j)
    rw [← B.sum_repr' (net v (w j))]
    simp only [h,zero_smul,sum_const_zero]
  intro j k
  rw [← B.sum_inner_mul_inner]
  refine sum_nonneg fun r _ => ?_
  have h := axis_sign z hs k (ht r k) j
  rw [flow_map,flow_map] at h
  rw [real_inner_comm]
  exact h

end UniqueCFT.Rigidity.Velocity.Circuit
end
