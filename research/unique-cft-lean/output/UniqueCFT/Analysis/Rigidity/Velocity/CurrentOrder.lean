module

public import UniqueCFT.Analysis.Rigidity.Velocity.Current
public import UniqueCFT.Analysis.Rigidity.Velocity.TransportOrder

/-! The scalar projection of a positive parcel increases strictly
on every traversed edge, in either orientation of the index interval.
Its chord has positive projection even when the polygon folds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {e : E} {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ}
    {i j k : ℕ} (hℓ : ∀ q, 0 ≤ l q)
    (ht : 0 < transport (fun t => ⟪e,current F p l b a t⟫) i j)

include ht

theorem transport_edge_up (hi : i ≤ k) (hj : k < j) :
    transport (fun t => ⟪e,current F p l b a t⟫) i j ≤ l k * ⟪e,p (k+1)-p k⟫ := by
  simpa only [← inner_sum,current_sum,real_inner_smul_right] using transport_up ht hi hj

theorem transport_edge_down (hj : j ≤ k) (hi : k < i) :
    transport (fun t => ⟪e,current F p l b a t⟫) i j ≤ l k * ⟪e,p k-p (k+1)⟫ := by
  rw [← neg_sub (p (k+1)) (p k),inner_neg_right,mul_neg]
  simpa only [← inner_sum,current_sum,real_inner_smul_right] using transport_down ht hj hi

include hℓ

theorem transport_mono (hi : i ≤ k) (hj : k < j) : ⟪e,p k⟫ < ⟪e,p (k+1)⟫ := by
  have h := pos_of_mul_pos_right (ht.trans_le (transport_edge_up ht hi hj)) (hℓ k)
  rwa [inner_sub_right,sub_pos] at h

theorem transport_anti (hj : j ≤ k) (hi : k < i) : ⟪e,p (k+1)⟫ < ⟪e,p k⟫ := by
  have h := pos_of_mul_pos_right (ht.trans_le (transport_edge_down ht hj hi)) (hℓ k)
  rwa [inner_sub_right,sub_pos] at h

omit ht hℓ in
private theorem strict_chord {f : ℕ → ℝ} (hi : i < j)
    (h : ∀ k, i ≤ k → k < j → f k < f (k+1)) : f i < f j := by
  change i+1 ≤ j at hi
  induction j, hi using Nat.le_induction with
  | base => exact h i le_rfl (Nat.lt_succ_self i)
  | succ n hn ih =>
    exact (ih fun k hk hk' => h k hk (Nat.lt_succ_of_lt hk')).trans
      (h n (Nat.le_of_lt hn) (Nat.lt_succ_self n))

theorem transport_positive : 0 < ⟪e,p j-p i⟫ := by
  rw [inner_sub_right,sub_pos]
  rcases lt_trichotomy i j with h|h|h
  · exact strict_chord (f := fun k => ⟪e,p k⟫) h (fun _ => transport_mono hℓ ht)
  · subst j
    exact ((transport_sign ht).2.not_ge (transport_sign ht).1.le).elim
  exact neg_lt_neg_iff.mp (strict_chord (f := fun k => -⟪e,p k⟫) h
    (fun _ hj hi => neg_lt_neg (transport_anti hℓ ht hj hi)))

end UniqueCFT.Rigidity.Velocity
end
