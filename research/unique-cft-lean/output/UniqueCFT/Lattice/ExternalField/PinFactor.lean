module

public import NonGaussianQFT.Deletion.DSSGibbsMeasure
import Mathlib.Tactic.Ring

/-!
# Finite fields approaching prescribed signs

The Boltzmann factor from a strong signed field, divided by its maximum
weight, converges to the indicator of the prescribed restriction. This
statement also handles the empty block.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open Filter Topology ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*}

/-- A field supported on a finite block with a common real strength. -/
def pinField (S : Finset V) (t : ℝ) (i : V) : ℝ := if i ∈ S then t else 0

theorem pinField_nonneg (S : Finset V) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ pinField S t := by
  intro i
  unfold pinField
  split
  · exact ht
  · exact le_rfl

theorem pinField_neg (S : Finset V) (t : ℝ) : pinField S (-t) = -pinField S t := by
  funext i
  by_cases hi : i ∈ S <;> simp [pinField, hi]

/-- A field pointing in the prescribed direction at every site of a block. -/
def patternField (S : Finset V) (w : ↥S → Bool) (t : ℝ) (i : V) : ℝ :=
  if hi : i ∈ S then sgn (w ⟨i, hi⟩) * t else 0

theorem patternField_const (S : Finset V) (a : Bool) (t : ℝ) :
    patternField S (fun _ => a) t = pinField S (sgn a * t) := by
  funext i
  simp [patternField, pinField]

variable [Fintype V]

/-- Change in relative weight at one configuration, with the maximum
possible gain divided out. -/
def pinFactor (S : Finset V) (w : ↥S → Bool) (σ : V → Bool) (t : ℝ) : ℝ :=
  Real.exp (-t * S.card) * Real.exp (∑ i, patternField S w t i * sgn (σ i))

private theorem pinFactor_eq (S : Finset V) (w : ↥S → Bool) (σ : V → Bool) (t : ℝ) :
    pinFactor S w σ t =
      Real.exp (t * ((∑ x ∈ S.attach, sgn (w x) * sgn (σ x.val)) - S.card)) := by
  rw [pinFactor, ← Real.exp_add, Finset.sum_attach_eq_sum_dite, mul_sub, Finset.mul_sum]
  apply congrArg Real.exp
  rw [neg_mul, neg_add_eq_sub]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold patternField
  split <;> ring

/-- A normalized field of diverging strength selects exactly the requested
pattern, independently of the graph and the other fields. -/
theorem tendsto_pinFactor (S : Finset V) (w : ↥S → Bool) (σ : V → Bool) :
    Tendsto (pinFactor S w σ) atTop
      (𝓝 (if (fun x : ↥S => σ x.val) = w then 1 else 0)) := by
  have hcard : (S.card : ℝ) = ∑ _x ∈ S.attach, (1 : ℝ) := by simp
  rw [show pinFactor S w σ = _ from funext (pinFactor_eq S w σ)]
  by_cases he : (fun x : ↥S => σ x.val) = w
  · subst w
    simpa only [sgn_sq, ← hcard, sub_self, mul_zero, Real.exp_zero, ↓reduceIte] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℝ)))
  · rw [ite_eq_right he]
    have hlt : (∑ x ∈ S.attach, sgn (w x) * sgn (σ x.val)) - S.card < 0 := by
      rw [sub_neg, hcard]
      apply Finset.sum_lt_sum
      · intro x _
        cases w x <;> cases σ x.val <;> norm_num [sgn]
      · obtain ⟨x, hx⟩ := Function.ne_iff.mp he
        refine ⟨x, Finset.mem_attach _ _, ?_⟩
        have hs : ∀ a b : Bool, a ≠ b → sgn b * sgn a < 1 := by
          rintro (_ | _) (_ | _) <;> norm_num [sgn]
        exact hs _ _ hx
    exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)

end UniqueCFT.Mixing
end
