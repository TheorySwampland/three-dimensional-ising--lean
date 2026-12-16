module

public import UniqueCFT.Entropy.Pulse.RampShelter
public import UniqueCFT.Entropy.Pulse.RampChain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximation and matching of two local replacements from below.
The original profiles bound each finite level, including every single
interval inserted when a layer has disconnected support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Layer.Ramp

open Set MeasureTheory

variable {L u v c M β γ δ C ε : ℝ} {f g : ℝ → ℝ}
    {A : Type*} {R : A → A → Prop} {read : (ℝ → ℝ) → A}

theorem Data.chain_below (d : Data L u v c M f) (hp : 0 < β) (he : β ≤ γ)
    (h : ∀ w z, (Band u v c γ f w ∧ w ≤ f) → (Band u v c γ f z ∧ z ≤ f) → Raise L β w z →
      Relation.EqvGen R (read w) (read z)) (n : ℕ) :
    Relation.EqvGen R (read (base u v c M β f)) (read (loweredLevel u v c M β f n)) := by
  induction n with
  | zero => rw [loweredLevel_zero hp]; exact .refl _
  | succ n ih =>
    exact .trans _ _ _ ih (h _ _ (d.lowered_band hp he n) (d.lowered_band hp he (n+1))
      (d.lowered_raise hp n))

theorem approximate_below (d : Data L u v c M f) (e : Data L u v c M g)
    (he : ∀ x, x ∉ Ioo u v → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C) (hε : 0 < ε)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, (Band u v c γ p w ∧ w ≤ p) → (Band u v c γ p z ∧ z ≤ p) → Raise L β w z →
        Relation.EqvGen R (read w) (read z)) :
    ∃ w z, (Band u v c γ f w ∧ w ≤ f) ∧ (Band u v c γ g z ∧ z ≤ g) ∧
      C * (∫ x, |f x - w x|) < ε ∧ C * (∫ x, |g x - z x|) < ε ∧
      Relation.EqvGen R (read w) (read z) := by
  have hL := (d.left.trans_le d.middle).trans d.right
  have hM := d.pos
  let K := C * (L + 6*M)
  have hk : 0 < K + 1 := by unfold K; positivity
  obtain ⟨β,hβ,hβ'⟩ := exists_between (lt_min (lt_min hγ hδ)
    (lt_min (lt_min d.left (sub_pos.mpr d.right)) (div_pos hε hk)))
  simp only [lt_min_iff] at hβ'
  obtain ⟨⟨hu,hv⟩,⟨⟨hl,hr⟩,ht⟩⟩ := hβ'
  obtain ⟨n,hn⟩ := exists_nat_gt (M/β)
  have hm := ((div_lt_iff₀ hβ).mp hn).le
  have hlt : C * (β * (L + 6*M)) < ε := by
    rw [show C * (β * (L + 6*M)) = β*K by unfold K; ring]
    linarith only [(lt_div_iff₀ hk).mp ht,hβ]
  have hf := d.chain_below hβ hu.le (step β hβ hv.le f (.inl rfl)) n
  have hg := e.chain_below hβ hu.le (step β hβ hv.le g (.inr rfl)) n
  rw [d.base_eq hβ e he] at hf
  exact ⟨_,_,d.lowered_band hβ hu.le n,e.lowered_band hβ hu.le n,
    (mul_le_mul_of_nonneg_left (d.lowered_error hβ hl.le hr.le hm) hc).trans_lt hlt,
    (mul_le_mul_of_nonneg_left (e.lowered_error hβ hl.le hr.le hm) hc).trans_lt hlt,
    .trans _ _ _ (.symm _ _ hf) hg⟩

end UniqueCFT.Geometry.Pulse.Layer.Ramp

namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Pulse.Layer Geometry.Pulse.Layer.Ramp MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily Ω ι} {s : RailFamily Ω κ} {a : Placement r} {b : Placement s}
    {L u t c M γ δ C : ℝ} {f g : ℝ → ℝ} {read : (ℝ → ℝ) → ι × κ}

theorem match_flat_below (v : Vacuum Ω) {β : ℝ} {p w z : ℝ → ℝ}
    (hw : Band u t c γ p w ∧ w ≤ p) (hz : Band u t c γ p z ∧ z ≤ p) (hr : Raise L β w z)
    (step : ∀ w z, (Band u t c γ p w ∧ w ≤ p) → (Band u t c γ p z ∧ z ≤ p) → Single L β w z →
      Nonempty (PairedOpening a b (read w) (read z))) :
    Relation.EqvGen (Matched a b) (read w) (read z) := by
  refine hr.induction_lip (P := fun y => Relation.EqvGen (Matched a b) (read w) (read y))
    hw.1.lip hz.1.lip (.refl _) ?_
  intro w' z' hw' hz' hl hu hsmall hpath
  have h₁ := hw.1.between hz.1 hw' hl (hsmall.mono.trans hu)
  have h₂ := hw.1.between hz.1 hz' (hl.trans hsmall.mono) hu
  have h₃ := hu.trans hz.2
  obtain ⟨o⟩ := step w' z' ⟨h₁,hsmall.mono.trans h₃⟩ ⟨h₂,h₃⟩ hsmall
  exact .trans _ _ _ hpath (.rel _ _ (o.matched v))

theorem LocalAlterations.of_ramps_below (v : Vacuum Ω)
    (d : Data L u t c M f) (e : Data L u t c M g)
    (he : ∀ x, x ∉ Ioo u t → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, (Band u t c γ p w ∧ w ≤ p) → (Band u t c γ p z ∧ z ≤ p) → Single L β w z →
        Nonempty (PairedOpening a b (read w) (read z)))
    (near : ∀ p, p = f ∨ p = g → ∀ w, (Band u t c γ p w ∧ w ≤ p) → ∀ ε : ℝ, 0 < ε →
      C * (∫ x, |p x - w x|) < ε →
      a.Near (read p).1 (read w).1 ε ∧ b.Near (read p).2 (read w).2 ε) :
    LocalAlterations a b (read f) (read g) := by
  intro ε hε
  obtain ⟨w,z,hw,hz,hu,ht,hpath⟩ := approximate_below (R := Matched a b) (read := read)
    d e he hγ hδ hc hε (fun β hβ hβ' p hp _ _ hf hg h =>
      match_flat_below v hf hg h (step β hβ hβ' p hp))
  obtain ⟨h₁,h₂⟩ := near f (.inl rfl) w hw ε hε hu
  obtain ⟨h₃,h₄⟩ := near g (.inr rfl) z hz ε hε ht
  exact ⟨read w,read z,h₁,h₂,h₃,h₄,hpath⟩

end UniqueCFT.Entropy.PulseWord.Algebra
end
