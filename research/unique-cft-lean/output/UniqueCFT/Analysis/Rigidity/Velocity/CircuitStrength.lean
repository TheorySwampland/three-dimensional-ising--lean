module

public import UniqueCFT.Analysis.Rigidity.Velocity.Current
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A block separated from its neighbours by weak tensions has
nonpositive first moment about each of its vertices. The surplus
retains the excess of every internal tension over the boundary
threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J p : ℕ → E} {a b c : ℕ} {t : ℝ}

def incoming (J : ℕ → E) (k : ℕ) := ∑ i ∈ range k, J i

omit [InnerProductSpace ℝ E] in
theorem incoming_next (J : ℕ → E) (k : ℕ) : incoming J (k+1) = incoming J k + J k :=
  sum_range_succ _ _

theorem interval_moment (J p : ℕ → E) (x : E) (hab : a ≤ b) :
    ∑ i ∈ Ico a (b+1), ⟪J i,p i-x⟫ =
      ⟪incoming J (b+1),p b-x⟫ - ⟪incoming J a,p a-x⟫ -
        ∑ k ∈ Ico a b, ⟪incoming J (k+1),p (k+1)-p k⟫ := by
  let g := fun i => ⟪incoming J i,p i-x⟫
  have h (i : ℕ) :
      ⟪J i,p i-x⟫ + ⟪incoming J (i+1),p (i+1)-p i⟫ = g (i+1) - g i := by
    simp only [g,incoming_next,inner_add_left,inner_sub_right]
    ring
  have hs := sum_congr (s₁ := Ico a b) rfl (fun i _ => h i)
  rw [sum_add_distrib,sum_Ico_eq_sub (fun i => g (i+1)-g i) hab,
    sum_range_sub g,sum_range_sub g] at hs
  rw [sum_Ico_eq_sub _ (hab.trans (Nat.le_succ _)),sum_range_succ,
    add_sub_right_comm,←sum_Ico_eq_sub _ hab,incoming_next,inner_add_left]
  unfold g at hs
  linarith only [hs]

omit [InnerProductSpace ℝ E] in
theorem center_span (p : ℕ → E) (ha : a ≤ c) (hb : c ≤ b) :
    ‖p a-p c‖ + ‖p b-p c‖ ≤ span (fun i => ‖p (i+1)-p i‖) a b := by
  have h {u v : ℕ} (hu : u ≤ v) :
      ‖p u-p v‖ ≤ span (fun i => ‖p (i+1)-p i‖) u v := by
    rw [←dist_eq_norm]
    exact (dist_le_Ico_sum_dist p hu).trans_eq (sum_congr rfl fun i _ => by
      rw [dist_comm,dist_eq_norm])
  rw [norm_sub_rev (p b),←span_add _ ha hb]
  exact add_le_add (h ha) (h hb)

theorem strength_moment (hab : a ≤ b) (ht : 0 ≤ t)
    (h₁ : ‖incoming J a‖ ≤ t) (h₂ : ‖incoming J (b+1)‖ ≤ t)
    (hJ : ∀ k ∈ Ico a b,
      ⟪incoming J (k+1),p (k+1)-p k⟫ = ‖incoming J (k+1)‖ * ‖p (k+1)-p k‖)
    {x : E} (hx : ‖p a-x‖ + ‖p b-x‖ ≤ span (fun i => ‖p (i+1)-p i‖) a b) :
    (∑ i ∈ Ico a (b+1), ⟪J i,p i-x⟫) +
      (∑ k ∈ Ico a b, (‖incoming J (k+1)‖-t) * ‖p (k+1)-p k‖) ≤ 0 := by
  have ha := (abs_real_inner_le_norm (incoming J a) (p a-x)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hb := (real_inner_le_norm (incoming J (b+1)) (p b-x)).trans
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  rw [interval_moment J p _ hab,sum_congr (s₁ := Ico a b) rfl hJ]
  simp only [sub_mul,sum_sub_distrib,←mul_sum]
  unfold span at hx
  linarith only [(abs_le.mp ha).1,hb,mul_le_mul_of_nonneg_left hx ht]

variable [FiniteDimensional ℝ E] {F : E → ℝ} {l u w : ℕ → ℝ}

theorem current_block (ha : a ≤ c) (hb : c ≤ b) (hℓ : ∀ k, 0 ≤ l k) (ht : 0 ≤ t)
    (h₁ : ‖incoming (Velocity.current F p l u w) a‖ ≤ t)
    (h₂ : ‖incoming (Velocity.current F p l u w) (b+1)‖ ≤ t)
    (hi : ∀ k ∈ Ico a b, t ≤ ‖incoming (Velocity.current F p l u w) (k+1)‖) :
    (∑ i ∈ Ico a (b+1), ⟪Velocity.current F p l u w i,p i-p c⟫) ≤ 0 := by
  refine le_trans (le_add_of_nonneg_right (sum_nonneg fun k hk =>
    mul_nonneg (sub_nonneg.mpr (hi k hk)) (norm_nonneg (p (k+1)-p k))))
    (strength_moment (ha.trans hb) ht h₁ h₂ ?_ (center_span p ha hb))
  intro k _
  rw [incoming,current_sum,real_inner_smul_left,real_inner_self_eq_norm_sq,
    norm_smul_of_nonneg (hℓ k),sq,mul_assoc]

end UniqueCFT.Rigidity.Velocity.Circuit
end
