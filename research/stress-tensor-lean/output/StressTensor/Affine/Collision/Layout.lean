module

public import StressTensor.Affine.Collision.Size
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Physical label distances need only agree with lattice distances
up to two mesh lengths. No midpoint or lower cutoff is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision

variable {X : Type*} [PseudoMetricSpace X]

structure Layout (b : ℕ) (L : ℝ) (g : Geometry) (s : ℕ) (p : X → Site) : Prop where
  plan : Plan b g.A L
  size : 1 ≤ (s : ℝ)
  lower : ∀ x y, dist x y * s ≤ (latticeRadius (p y - p x) : ℝ) + 2
  upper : ∀ x y, (latticeRadius (p y - p x) : ℝ) ≤ dist x y * s + 2

namespace Layout

variable {b N s : ℕ} {L a c gap : ℝ} {g : Geometry} {p : X → Site}
    {x y : X} {d : Fin N} {o : Site} (h : Layout b L g s p)

include h

theorem pos : (0 : ℝ) < s := zero_lt_one.trans_le h.size

theorem fit (i : Fin N) :
    Fits L s (g.s.width i) (depth g.A (g.s.width i * s)) :=
  h.plan.fits_self (g.s.width_pos _) h.size ((width_le _ _).trans g.s.small)

theorem clear (hx : (latticeRadius (p x - o) : ℝ) ≤ g.s.l * s / 2)
    (ha : 0 < a) (hl : a ≤ g.s.l) (hgap : a ≤ 4 * gap) :
    Clear s g.s.l o p x gap (shell (depth g.A (a * s))) := by
  have hs := h.pos
  have h₁ := h.plan.shell_le (show 0 ≤ a * s by positivity)
  refine ⟨by linarith [mul_le_mul_of_nonneg_right hl hs.le], fun y he => ?_⟩
  rcases lt_or_ge (a * s) g.A with hw | hw
  · simp [depth_one hw, shell]
  rw [shell_eq (h.plan.big hw).1]
  exact_mod_cast (show (depth g.A (a * s) : ℝ) ≤ latticeRadius (p y - p x) by
    linarith [h.lower x y, mul_le_mul_of_nonneg_right hgap hs.le,
      mul_le_mul_of_nonneg_right he hs.le, (h.plan.big hw).2.1, h.plan.large])

theorem single (hx : (latticeRadius (p x - o) : ℝ) ≤ g.s.l * s / 2) (ha : g.s.Level N a) :
    ∃ t, Clear s g.s.l o p x (a / (g.A * (g.A + 1))) (shell t) ∧
      Fits L s a t ∧ (t = 1 ∨ 4 ≤ t) := by
  let q := a / (g.A * (g.A + 1))
  have hp := ha.pos
  have hA := g.A_pos
  have hq : 0 < q := by unfold q; positivity
  have hl : q ≤ g.s.l :=
    (div_le_self hp.le (by nlinarith [g.large] : 1 ≤ g.A * (g.A + 1))).trans (level_le ha)
  refine ⟨depth g.A (q * s), h.clear hx hq hl (by change q ≤ 4 * q; linarith),
    h.plan.fits hp h.size (mul_le_of_le_one_left (Nat.cast_nonneg _) (hl.trans g.s.small)) ?_,
    h.plan.split _⟩
  unfold q
  exact le_of_eq (by field_simp)

theorem bin (hd : g.s.bin d (dist x y)) :
    g.s.width d * s / 2 ≤ (latticeRadius (p y - p x) : ℝ) + 2 ∧
    (latticeRadius (p y - p x) : ℝ) ≤ g.s.width d * s + 2 := by
  have h₁ := mul_le_mul_of_nonneg_right hd.1.le (Nat.cast_nonneg s (α := ℝ))
  have h₂ := mul_le_mul_of_nonneg_right hd.2 (Nat.cast_nonneg s (α := ℝ))
  exact ⟨by linarith [h.lower x y], by linarith [h.upper x y]⟩

theorem inner (hd : g.s.bin d (dist x y)) :
    Inner (p x) (p y) (depth g.A (g.s.width d * s)) (surround (g.s.width d * s)) := by
  let z := g.s.width d * s
  have hz := mul_pos (g.s.width_pos d) h.pos
  obtain ⟨h₁, h₂⟩ := h.bin hd
  refine ⟨surround_large _, (h.plan.compare_self hz.le).1, ?_, ?_⟩
  · exact_mod_cast (show (latticeRadius (p y - p x) : ℝ) + depth g.A z ≤ surround z by
      unfold z
      linarith [h.plan.depth_le hz.le, surround_lower (g.s.width d * s)])
  · rcases lt_or_ge (g.s.width d * s) g.A with ha | ha
    · exact Or.inl (depth_one ha)
    refine Or.inr ⟨(h.plan.big ha).1, ?_⟩
    exact_mod_cast (show 2 * (depth g.A z : ℝ) ≤ latticeRadius (p y - p x) by
      unfold z
      linarith [(h.plan.big ha).2.1, g.large, h.plan.large])

theorem tiny {v z : ℝ} (hz : 0 ≤ z) (hv : v < g.A) (hh : g.A * z ≤ 4 * v) :
    depth g.A z = 1 := by
  apply depth_one
  by_contra! hge
  have hp := h.plan.large
  nlinarith [mul_le_mul_of_nonneg_left hge g.A_pos.le]

theorem pair (hx : (latticeRadius (p x - o) : ℝ) ≤ g.s.l * s / 2)
    (hd : g.s.bin d (dist x y)) (ha : g.s.Level N a) (hsep : g.A * dist x y < a) :
    ∃ t r m, Clear s g.s.l o p x (g.pairWidth (dist x y) a / 4) (shell m) ∧
      EvenRule b (p x) (p y) t r m ∧ Fits L s (g.s.width d) t ∧ Fits L s a m ∧
      t ≤ r ∧ (r : ℝ) ≤ L * t := by
  let q := g.pairWidth (dist x y) a
  let z := g.s.width d * s
  have ha₀ := ha.pos
  have hA := g.A_pos
  have hq : 0 < q := (div_pos ha₀ hA).trans_le (le_max_left _ _)
  have hq' : q ≤ g.s.l := (g.pairWidth_le ha₀ hsep).trans (level_le ha)
  have hc := h.clear hx hq hq' (gap := q / 4) (by linarith)
  have hf : Fits L s a (depth g.A (q * s)) := by
    apply h.plan.fits ha₀ h.size (mul_le_of_le_one_left (Nat.cast_nonneg _) (hq'.trans g.s.small))
    have hu := (div_le_iff₀ hA).mp (show a / g.A ≤ q from le_max_left _ _)
    have hl : a ≤ g.A * (g.A + 1) * q := by nlinarith [show 0 ≤ g.A * g.A * q by positivity]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)
  have hz : 0 ≤ z := mul_nonneg (g.s.width_pos d).le (Nat.cast_nonneg _)
  have hq₁ : g.A * dist x y ≤ q := le_max_right _ _
  have hsep' : g.A * z ≤ 4 * (q * s) := by
    have hk : g.A * g.s.width d ≤ 4 * q := by
      linarith [mul_le_mul_of_nonneg_left hd.1.le hA.le]
    unfold z
    linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg s (α := ℝ))]
  rcases lt_or_ge (q * s) g.A with ht | ht
  · have he := h.tiny hz ht hsep'
    refine ⟨depth g.A z, 1, depth g.A (q * s), hc, Or.inl ⟨he, rfl, depth_one ht⟩,
      h.fit _, hf, he.le, ?_⟩
    simpa only [he, Nat.cast_one, mul_one] using h.plan.one_le
  exact ⟨depth g.A z, surround z, depth g.A (q * s), hc,
    Or.inr ⟨h.inner hd, h.plan.transfer hz ht hsep'⟩, h.fit _, hf, h.plan.compare_self hz⟩

end Layout
end StressTensor.Affine.Collision
end
