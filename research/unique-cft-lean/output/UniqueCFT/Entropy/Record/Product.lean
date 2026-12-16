module

public import UniqueCFT.Entropy.Record.Mixture

/-!
# Product domination from the two classical density bounds

For each middle record use the conditional shell law as the weight in
Cauchy–Schwarz. One copy of the joint site and shell probability is then
summed exactly. Consequently each of the two classical bounds enters
the final coefficient only once.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual

open Matrix
open scoped Kronecker MatrixOrder

variable {M Z A B U V : Type*}
    [Fintype M] [Fintype Z] [Fintype A] [Fintype B] [Fintype U] [Fintype V]

/-- A shell probability with the middle held fixed, before normalization.
The joint table is indexed by the two endpoints. -/
theorem amplitude_sq_bound {C p q : ℝ} {P Q : U → V → ℝ}
    (hP : ∀ u v, 0 < P u v) (hQ : ∀ u v, 0 ≤ Q u v)
    (ht : ∑ u, ∑ v, Q u v = q)
    (h : ∀ u v, Q u v * p ≤ C * q * P u v) :
    (∑ u, ∑ v, (Q u v / Real.sqrt (P u v)) ^ 2) * p ≤ C * q * q := by
  calc
    _ ≤ ∑ u, ∑ v, C * q * Q u v := by
      simp only [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      rw [div_pow, Real.sq_sqrt (hP u v).le, div_mul_eq_mul_div, div_le_iff₀ (hP u v)]
      have hl := mul_le_mul_of_nonneg_right (h u v) (hQ u v)
      linarith only [hl]
    _ = _ := by rw [← ht]; simp only [Finset.mul_sum]

/-- Recover the density matrix by summing the amplitudes over the shell
before forming each outer product. -/
def shellState (H : M × Z → U → V → ℝ) : Matrix (U × V) (U × V) ℝ :=
  ∑ m, outer (fun x : U × V => ∑ z, H (m,z) x.1 x.2)

omit [Fintype U] [Fintype V] in
theorem shellState_apply (H : M × Z → U → V → ℝ) (x y : U × V) :
    shellState H x y = ∑ m, (∑ z, H (m,z) x.1 x.2) * ∑ z, H (m,z) y.1 y.2 := by
  simp only [shellState, Matrix.sum_apply, outer, vecMulVec_apply]

theorem productBound_shellState {H : M × Z → U → V → ℝ}
    {l : M × Z → A} {r : M × Z → B} (F : ShellFactors l r H)
    {q : M × Z → ℝ} {p : M → ℝ} {C D : ℝ} (hC : 0 ≤ C)
    (hq : ∀ i, 0 < q i) (hq₁ : ∑ i, q i = 1)
    (hp : ∀ m, 0 < p m) (ht : ∀ m, ∑ z, q (m,z) = p m)
    (hc : ∀ m z, (∑ u, ∑ v, H (m,z) u v ^ 2) * p m ≤ C * q (m,z) * q (m,z))
    (hlabel : LabelBound q l r D) :
    ProductBound (shellState H) (C * D) := by
  let a (i : M × Z) (x : U × V) := F.left (l i) x.1 * F.right (r i) x.2
  have hstep (m : M) :
      outer (fun x : U × V => ∑ z, H (m,z) x.1 x.2) ≤
        C • ∑ z, q (m,z) • outer (a (m,z)) := by
    have he : (fun x : U × V => ∑ z, H (m,z) x.1 x.2) =
        ∑ z, F.coeff (m,z) • a (m,z) := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, a, F.factor]
    rw [he]
    refine outer_sum_le (p := fun z => q (m,z) / p m) (fun z => a (m,z))
      (fun z => div_pos (hq _) (hp m)) ?_ (fun z => (hq _).le) hC ?_
    · rw [← Finset.sum_div, ht, div_self (hp m).ne']
    · intro z
      rw [← mul_div_assoc, le_div_iff₀ (hp m), ← F.norm_sq]
      exact hc m z
  obtain ⟨τ, η, hτ, hτ₁, hη, hη₁, hmix⟩ :=
    productBound_of_mixture (fun i => (hq i).le) hq₁ hlabel F.left_unit F.right_unit
  refine ⟨τ, η, hτ, hτ₁, hη, hη₁, ?_⟩
  rw [← smul_smul]
  refine le_trans ?_ (smul_le hmix hC)
  rw [Fintype.sum_prod_type, Finset.smul_sum]
  exact Finset.sum_le_sum fun m _ => hstep m

end UniqueCFT.Entropy.Mutual
end
