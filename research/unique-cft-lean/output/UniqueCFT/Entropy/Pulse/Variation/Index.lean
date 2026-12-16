module

public import UniqueCFT.Entropy.Pulse.Variation.Replace
import Mathlib.Tactic.Linarith

/-! Both placements use the same directed set of changes. The two
rails of a single shape must be outward from the same original word. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord

variable {R h τ k : ℝ} (s : Speed R h τ k) {p q : Path} {f g : Shape}

abbrev Index (p q : Path) := {f : Shape // Outward s p f ∨ Outward s q f}

def first (p q : Path) : Index s p q := ⟨curve s p,.inl (original s p)⟩
def last (p q : Path) : Index s p q := ⟨curve s q,.inr (original s q)⟩

variable {s}

theorem near_of_endpoint (hg : Outward s q g) (he : Path.endpoint p = Path.endpoint q) (i : Bool) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k p i - ε ≤ x →
      g i x = curve s p i x := by
  obtain ⟨η,hη,hh⟩ := hg.near i
  rw [← offset_eq R h τ k he i] at hh
  refine ⟨min η (τ*h),lt_min hη (mul_pos s.shoulder s.step),fun x hx => ?_⟩
  have h₁ := min_le_left η (τ*h)
  have h₂ := min_le_right η (τ*h)
  exact (hh _ (hx.imp (fun h => h.trans h₁) (fun h => by linarith only [h,h₁]))).trans
    (curve_near s he i (hx.imp (fun h => h.trans h₂) (fun h => by linarith only [h,h₂]))).symm

theorem Outward.inf (hf : Outward s p f) (hg : Outward s q g)
    (he : Path.endpoint p = Path.endpoint q) : Outward s p (f ⊓ g) where
  lip i := (hf.lip i).min (hg.lip i)
  le := inf_le_left.trans hf.le
  near i := by
    obtain ⟨ε,hε,hh⟩ := hf.near i
    obtain ⟨η,hη,hg⟩ := near_of_endpoint hg he i
    refine ⟨min ε η,lt_min hε hη,fun x hx => ?_⟩
    have h₁ := min_le_left ε η
    have h₂ := min_le_right ε η
    change min (f i x) (g i x) = _
    rw [hh x (hx.imp (fun h => h.trans h₁) (fun h => by linarith only [h,h₁])),
      hg x (hx.imp (fun h => h.trans h₂) (fun h => by linarith only [h,h₂])),min_self]

theorem admissible_inf (he : Path.endpoint p = Path.endpoint q) (j k : Index s p q) :
    Outward s p (j.val ⊓ k.val) ∨ Outward s q (j.val ⊓ k.val) := by
  rcases j.property with h|h <;> rcases k.property with g|g
  · exact .inl (h.inf g rfl)
  · exact .inl (h.inf g he)
  · exact .inr (h.inf g he.symm)
  · exact .inr (h.inf g rfl)

def lower (he : Path.endpoint p = Path.endpoint q) (j k : Index s p q) : Index s p q :=
  ⟨j.val ⊓ k.val,admissible_inf he j k⟩

theorem common (he : Path.endpoint p = Path.endpoint q) (j k : Index s p q) :
    ∃ m, m ≤ j ∧ m ≤ k :=
  ⟨lower he j k,show j.val ⊓ k.val ≤ j.val from inf_le_left,
    show j.val ⊓ k.val ≤ k.val from inf_le_right⟩

/-- Taking the upper rail from the larger exterior and the lower rail
from the smaller one preserves the same original upper bound. -/
def splice (f g : Shape) : Shape := fun i => if i then f i else g i

theorem Outward.splice (hf : Outward s p f) (hg : Outward s q g)
    (he : Path.endpoint p = Path.endpoint q) (h : g false ≤ curve s p false) :
    Outward s p (splice f g) where
  lip i := by cases i; exact hg.lip false; exact hf.lip true
  le i := by cases i; exact h; exact hf.le true
  near i := by cases i; exact near_of_endpoint hg he false; exact hf.near true

def middle (he : Path.endpoint p = Path.endpoint q) (j k : Index s p q) (h : k ≤ j) :
    Index s p q := by
  refine ⟨splice j.val k.val,?_⟩
  rcases j.property with hj|hj <;> rcases k.property with hk|hk
  · exact .inl (hj.splice hk rfl ((h false).trans (hj.le _)))
  · exact .inl (hj.splice hk he ((h false).trans (hj.le _)))
  · exact .inr (hj.splice hk he.symm ((h false).trans (hj.le _)))
  · exact .inr (hj.splice hk rfl ((h false).trans (hj.le _)))

theorem le_middle (he : Path.endpoint p = Path.endpoint q) {j k : Index s p q} (h : k ≤ j) :
    k ≤ middle he j k h := by
  intro i
  cases i
  · exact le_rfl
  · exact h true

theorem middle_le (he : Path.endpoint p = Path.endpoint q) {j k : Index s p q} (h : k ≤ j) :
    middle he j k h ≤ j := by
  intro i
  cases i
  · exact h false
  · exact le_rfl

end UniqueCFT.Entropy.Pulse.Variation
end
