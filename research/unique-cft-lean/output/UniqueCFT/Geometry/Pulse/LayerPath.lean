module

public import UniqueCFT.Geometry.Pulse.Layer
public import UniqueCFT.Geometry.Pulse.RailLip
import Mathlib.Tactic.Linarith

/-! Finite flat lifts of an individual guarded profile. The auxiliary
height is shifted down near the endpoints, ensuring that even the
first change is compactly contained in the original interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer

open Set

def mark (L β : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x + min (β/2) (min x (L-x) - β/2)

def stage (L β : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  min 0 (f x + β) + stack β n (mark L β f x)

/-- Only the height above a single constant background is changed.
Several disjoint components of the same flat level are allowed. -/
structure Raise (L β : ℝ) (f g : ℝ → ℝ) : Prop where
  mono : f ≤ g
  height : ∀ x, g x ≤ f x + β
  flat : ∃ c : ℝ, closure {x | g x ≠ f x} ⊆ Ioo 0 L ∩ interior {x | f x = c}

variable {L β : ℝ} {f : ℝ → ℝ} {x : ℝ}

theorem Lip.mark (hf : Lip f) (L β : ℝ) : Lip (Layer.mark L β f) :=
  hf.add ((Lip.const _).min ((Lip.identity.min ((Lip.const L).sub Lip.identity)).sub (Lip.const _)))

theorem Lip.stack (hf : Lip f) (β : ℝ) (n : ℕ) : Lip (fun x => Layer.stack β n (f x)) := by
  induction n with
  | zero => exact Lip.const 0
  | succ n ih =>
    exact ih.add ((Lip.const β).min ((Lip.const 0).max (hf.sub (Lip.const _)).double))

theorem Lip.stage (hf : Lip f) (L β : ℝ) (n : ℕ) : Lip (Layer.stage L β f n) :=
  ((Lip.const 0).min (hf.add (Lip.const β))).add ((hf.mark L β).stack β n)

theorem mark_le (L β : ℝ) (f : ℝ → ℝ) (x : ℝ) : mark L β f x ≤ f x + β/2 :=
  add_le_add_right (min_le_left _ _) _

/-- A shoulder at least one layer high is kept on each end. -/
def Shoulder (L β : ℝ) (f : ℝ → ℝ) := ∀ x, x ≤ β ∨ L-β ≤ x → f x = 0

theorem Shoulder.near (h : Shoulder L β f) (hβ : 0 < β)
    (hx : x ≤ β/4 ∨ L-β/4 ≤ x) : f x = 0 ∧ mark L β f x < 0 := by
  have hs := h x (hx.imp (fun he => by linarith) (fun he => by linarith))
  have he : min x (L-x) ≤ β/4 := hx.elim (fun hn => (min_le_left _ _).trans hn)
    (fun hn => (min_le_right _ _).trans (by linarith only [hn]))
  refine ⟨hs, ?_⟩
  rw [mark,hs,zero_add]
  exact lt_of_le_of_lt (min_le_right _ _) (by linarith only [hβ,he])

theorem Shoulder.profile (h : Shoulder L β f) (hβ : 0 < β) (hf : Lip f) (n : ℕ) :
    Profile L (stage L β f n) := by
  refine ⟨hf.stage L β n, β/4, by positivity, fun x hx => ?_⟩
  obtain ⟨he,hn⟩ := h.near hβ hx
  rw [stage, stack_zero hβ n hn.le, he, zero_add, min_eq_left hβ.le, add_zero]

theorem stage_initial (L β : ℝ) (f : ℝ → ℝ) : stage L β f 0 ≤ 0 := by
  intro x
  simp [stage,stack]

theorem stage_le (hβ : 0 < β) (L : ℝ) (f : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    stage L β f n x ≤ f x + β := by
  unfold stage
  rcases le_total (mark L β f x) 0 with he | he
  · rw [stack_zero hβ n he, add_zero]
    exact min_le_right _ _
  have hu := (stack_bounds hβ n he).2
  linarith only [hu, mark_le L β f x, min_le_left (0:ℝ) (f x + β)]

theorem Shoulder.finish (h : Shoulder L β f) (hβ : 0 < β) (hf : Profile L f) :
    ∃ n : ℕ, f ≤ stage L β f n := by
  obtain ⟨M,hM⟩ := hf.bounded
  obtain ⟨n,hn⟩ := exists_nat_gt (M/β)
  refine ⟨n, fun x => ?_⟩
  have hm := (hM x).trans ((div_lt_iff₀ hβ).mp hn).le
  unfold stage
  rcases le_or_gt (f x) 0 with hx | hx
  · have h₁ : f x ≤ min 0 (f x+β) := le_min hx (by linarith)
    rcases le_total (mark L β f x) 0 with he | he
    · rw [stack_zero hβ n he, add_zero]
      exact h₁
    · exact h₁.trans (le_add_of_nonneg_right ((le_min (mul_nonneg (Nat.cast_nonneg _) hβ.le)
        he).trans (stack_bounds hβ n he).1))
  have hs : β < x ∧ x < L-β := by
    by_contra! he
    exact hx.ne' (h x (or_iff_not_imp_left.mpr fun hy => he (lt_of_not_ge hy)))
  have ht : β/2 ≤ min x (L-x) - β/2 := by
    linarith only [le_min hs.1.le (show β ≤ L-x by linarith only [hs.2])]
  have hf' : f x ≤ mark L β f x := by
    rw [mark, min_eq_left ht]
    exact le_add_of_nonneg_right (half_pos hβ).le
  rw [min_eq_left (add_nonneg hx.le hβ.le), zero_add]
  exact (le_min hm hf').trans (stack_bounds hβ n (hx.le.trans hf')).1

theorem Shoulder.raise (h : Shoulder L β f) (hβ : 0 < β) (hf : Lip f) (n : ℕ) :
    Raise L β (stage L β f n) (stage L β f (n+1)) := by
  refine ⟨fun x => ?_,fun x => ?_,n*β,?_⟩
  · simp only [stage,stack, ← add_assoc]
    exact le_add_of_nonneg_right (ramp_bounds hβ _ _).1
  · simp only [stage,stack, ← add_assoc]
    exact add_le_add_right (ramp_bounds hβ _ _).2 _
  have he : closure {x | stage L β f (n+1) x ≠ stage L β f n x} ⊆
      {x | n*β ≤ mark L β f x} := by
    apply closure_minimal _ (isClosed_le continuous_const (hf.mark L β).continuous)
    intro x hx
    exact le_of_not_gt fun hlt => hx (by rw [stage, stage, stack, ramp_zero hβ hlt.le, add_zero])
  refine he.trans fun x hx => ?_
  change (n:ℝ)*β ≤ mark L β f x at hx
  have hx₀ := (mul_nonneg (Nat.cast_nonneg _) hβ.le).trans hx
  refine ⟨?_,?_⟩
  · have hv : ¬(x ≤ β/4 ∨ L-β/4 ≤ x) := fun hu => (h.near hβ hu).2.not_ge hx₀
    rw [not_or, not_le, not_le] at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · apply interior_maximal (t := {y | (n:ℝ)*β - β/2 < mark L β f y})
      _ (isOpen_lt continuous_const (hf.mark L β).continuous)
    · exact show (n:ℝ)*β - β/2 < mark L β f x by linarith
    · intro y hy
      change (n:ℝ)*β - β/2 < mark L β f y at hy
      have hn : 0 ≤ f y+β := by
        linarith only [hy, mark_le L β f y, mul_nonneg (Nat.cast_nonneg n) hβ.le]
      change stage L β f n y = _
      rw [stage, min_eq_left hn, zero_add, stack_full hβ hy.le]

end UniqueCFT.Geometry.Pulse.Layer
end
