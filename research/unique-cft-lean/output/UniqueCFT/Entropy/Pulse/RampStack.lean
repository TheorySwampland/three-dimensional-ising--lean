module

public import UniqueCFT.Entropy.Pulse.RampIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite common approximation of two local profiles

Only the original profiles must agree off the interior interval.
The admissible upper error is fixed in advance, independently of the
desired precision. A single lower platform connects the two finite
stacks at each mesh size.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp

open Set MeasureTheory

/-- Uniform room above one target, with a fixed exterior collar. -/
structure Band (u v c γ : ℝ) (f w : ℝ → ℝ) : Prop where
  lip : Lip w
  lower : ∀ x, c ≤ w x
  upper : ∀ x, w x ≤ f x + γ
  agree : ∀ x, x ∉ Icc (u-γ) (v+γ) → w x = f x

variable {L u v c M β γ δ C ε : ℝ} {f g w z : ℝ → ℝ}
    {A : Type*} {R : A → A → Prop} {read : (ℝ → ℝ) → A}

theorem Band.between (h : Band u v c γ f w) (k : Band u v c γ f z)
    {y : ℝ → ℝ} (hy : Lip y) (h₁ : w ≤ y) (h₂ : y ≤ z) : Band u v c γ f y :=
  ⟨hy,fun x => (h.lower x).trans (h₁ x),fun x => (h₂ x).trans (k.upper x),
    fun x hx => le_antisymm ((h₂ x).trans_eq (k.agree x hx)) ((h.agree x hx).symm.le.trans (h₁ x))⟩

theorem Data.band (d : Data L u v c M f) (hp : 0 < β) (he : β ≤ γ) (n : ℕ) :
    Band u v c γ f (level u v c M β f n) := by
  refine ⟨level_lip d.lip _ _ _ _ _ _, d.above_floor hp n, ?_, ?_⟩
  · intro x
    exact (d.below hp n x).trans (add_le_add_right (by linarith only [he,hp]) _)
  · intro x hx
    apply d.outside hp
    by_contra! hn
    exact hx ⟨by linarith only [hn.1,he], by linarith only [hn.2,he]⟩

theorem Data.chain (d : Data L u v c M f) (hp : 0 < β) (he : β ≤ γ)
    (h : ∀ w z, Band u v c γ f w → Band u v c γ f z → Raise L β w z →
      Relation.EqvGen R (read w) (read z)) (n : ℕ) :
    Relation.EqvGen R (read (base u v c M β f)) (read (level u v c M β f n)) := by
  induction n with
  | zero => rw [level_zero]; exact .refl _
  | succ n ih =>
    exact .trans _ _ _ ih (h _ _ (d.band hp he n) (d.band hp he (n+1)) (d.raise hp n))

/-- A single pair of stacks, with an absolute error bound measured
in any prescribed nonnegative multiple of the horizontal integral. -/
theorem approximate (d : Data L u v c M f) (e : Data L u v c M g)
    (he : ∀ x, x ∉ Ioo u v → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C) (hε : 0 < ε)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, Band u v c γ p w → Band u v c γ p z → Raise L β w z →
        Relation.EqvGen R (read w) (read z)) :
    ∃ w z, Band u v c γ f w ∧ Band u v c γ g z ∧
      C * (∫ x, |f x - w x|) < ε ∧ C * (∫ x, |g x - z x|) < ε ∧
      Relation.EqvGen R (read w) (read z) := by
  have hL := (d.left.trans_le d.middle).trans d.right
  have hM := d.pos
  let K := C * (L/2 + 6*M)
  have hk : 0 < K + 1 := by unfold K; positivity
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min (lt_min hγ hδ)
    (lt_min (lt_min d.left (sub_pos.mpr d.right)) (div_pos hε hk)))
  obtain ⟨⟨hu,hv⟩,⟨⟨hl,hr⟩,ht⟩⟩ :=
    (show (β ≤ γ ∧ β ≤ δ) ∧ ((β ≤ u ∧ β ≤ L-v) ∧ β < ε/(K+1)) from by
      simp only [lt_min_iff] at hβ'
      exact ⟨⟨hβ'.1.1.le,hβ'.1.2.le⟩,⟨hβ'.2.1.1.le,hβ'.2.1.2.le⟩,hβ'.2.2⟩)
  obtain ⟨n,hn⟩ := exists_nat_gt (M/β)
  have hm := ((div_lt_iff₀ hβ).mp hn).le
  have hlt : C * (β * (L/2 + 6*M)) < ε := by
    rw [show C * (β * (L/2 + 6*M)) = β*K by unfold K; ring]
    linarith only [(lt_div_iff₀ hk).mp ht,hβ]
  have hf := d.chain hβ hu (step β hβ hv f (.inl rfl)) n
  have hg := e.chain hβ hu (step β hβ hv g (.inr rfl)) n
  rw [d.base_eq hβ e he] at hf
  exact ⟨_,_,d.band hβ hu n,e.band hβ hu n,
    (mul_le_mul_of_nonneg_left (d.error hβ hl hr hm) hc).trans_lt hlt,
    (mul_le_mul_of_nonneg_left (e.error hβ hl hr hm) hc).trans_lt hlt,
    .trans _ _ _ (.symm _ _ hf) hg⟩

end UniqueCFT.Geometry.Pulse.Layer.Ramp
end
