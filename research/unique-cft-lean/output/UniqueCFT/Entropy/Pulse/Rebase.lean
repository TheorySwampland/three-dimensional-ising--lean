module

public import UniqueCFT.Entropy.Pulse.Placement
import Mathlib.Tactic.Linarith

/-!
# Changing the reference of a signed measurement

When a segment moves, the legal intermediate profiles need not include
the global flat profile. Restrict the two rail maps to such a family and
take any one of its members as reference. Returning to the global
normalization adds the same constant at both ends of every local change.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]

def RailData.pull (r : RailData H ι) (f : κ → ι) (hf : Monotone f)
    (hc : ∀ i j : κ, ∃ k, k ≤ i ∧ k ≤ j) : RailData H κ where
  upper := r.upper ∘ f
  lower := r.lower ∘ f
  cap := r.cap
  upper_mono := r.upper_mono.comp hf
  lower_mono := r.lower_mono.comp hf
  common := hc
  apart i := r.apart (f i)
  upper_cap i := r.upper_cap (f i)
  lower_cap i := r.lower_cap (f i)
  upper_test i := r.upper_test (f i)
  lower_test i := r.lower_test (f i)
  cap_test := r.cap_test

def RailFamily.pull (r : RailFamily Ω ι) (f : κ → ι) (hf : Monotone f)
    (hc : ∀ i j : κ, ∃ k, k ≤ i ∧ k ≤ j) : RailFamily Ω κ where
  toRailData := r.toRailData.pull f hf hc
  mixed := fun hij hjk => r.mixed (hf hij) (hf hjk)
  finite := fun hij => r.finite (hf hij)

theorem RailFamily.signed_pull (r : RailFamily Ω ι) (v : Vacuum Ω) (f : κ → ι)
    (hf : Monotone f) (hc : ∀ i j : κ, ∃ k, k ≤ i ∧ k ≤ j) (flat : ι) (i j : κ) :
    r.signed flat (f j) = (r.pull f hf hc).signed i j + r.signed flat (f i) := by
  obtain ⟨k,hki,hkj⟩ := hc i j
  rw [(r.pull f hf hc).signed_eq v hki hkj]
  change _ = (r.cost (f k) (f j) - r.cost (f k) (f i)) + _
  linarith only [r.signed_add v flat (hf hki), r.signed_add v flat (hf hkj)]

def Reading.shift (c : ℝ) (s : Reading) : Reading := ⟨s.loss, s.signed + c⟩

def shiftPair (c : ℝ × ℝ) (s : Reading × Reading) :=
  (s.1.shift c.1, s.2.shift c.2)

variable {G : Gain H} {s t : Reading × Reading}

theorem Wedge.Measures.shift {w : Wedge G} {x y : Reading} (h : w.Measures x y)
    (c : ℝ) : w.Measures (x.shift c) (y.shift c) := by
  refine ⟨h.before, h.after, ?_, h.finite_after, h.finite_total⟩
  simp only [Reading.shift, h.signed, add_right_comm _ w.capped.toReal c]

theorem Step.shift (h : Step G s t) (c : ℝ × ℝ) :
    Step G (shiftPair c s) (shiftPair c t) := by
  obtain ⟨w,w',o,o',h₁,h₂,hf,he,ht⟩ := h
  exact ⟨w,w',o,o',h₁.shift _,h₂.shift _,hf,he,ht⟩

theorem shift_chain (h : Relation.EqvGen (Step G) s t) (c : ℝ × ℝ) :
    Relation.EqvGen (Step G) (shiftPair c s) (shiftPair c t) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (Step.shift h c)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

theorem Reading.Converges.shift {a : ℕ → Reading} {b : Reading} (h : Reading.Converges a b)
    (c : ℝ) : Reading.Converges (fun n => (a n).shift c) (b.shift c) :=
  ⟨h.loss,h.signed.add_const c⟩

theorem Approximates.shift (h : Approximates G s t) (c : ℝ × ℝ) :
    Approximates G (shiftPair c s) (shiftPair c t) := by
  obtain ⟨a,b,he,ha,ha',hb,hb'⟩ := h
  exact ⟨shiftPair c ∘ a, shiftPair c ∘ b, fun n => shift_chain (he n) c,
    ha.shift _,ha'.shift _,hb.shift _,hb'.shift _⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
