module

public import StressTensor.Affine.Collision.Layout
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The two triple geometries. Widths in this file are already in
lattice units. Each may be much smaller than one, independently of
the outer scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision

/-- Information shared by the isolated and obstructed triples. -/
structure Triple (A a c f : ℝ) (x y z : Site) : Prop where
  first : 0 ≤ a
  second : 0 ≤ c
  span : A * (a + c) ≤ 4 * f
  bound : (latticeRadius (y - x) : ℝ) ≤ a + 2
  next : (latticeRadius (z - y) : ℝ) ≤ c + 2
  lower : a / 2 ≤ (latticeRadius (y - x) : ℝ) + 2
  near : a / 2 ≤ (latticeRadius (z - x) : ℝ) + 2
  last : c / 2 ≤ (latticeRadius (z - y) : ℝ) + 2
  inner : Inner x y (depth A a) (surround a)

namespace Triple

variable {b : ℕ} {A L a c f : ℝ} {x y z : Site} (h : Triple A a c f x y z) (p : Plan b A L)
include h p

private theorem tiny (hf : f < A) : depth A a = 1 ∧ depth A c = 1 := by
  have hz : a + c < A := by
    by_contra! hg
    nlinarith [h.span, mul_le_mul_of_nonneg_left hg p.pos.le, p.large]
  exact ⟨depth_one (by linarith [h.second]), depth_one (by linarith [h.first])⟩

private theorem cover {m : ℕ} (hm : m ≤ depth A c) :
    latticeRadius (y - x) + m ≤ surround (a + c) ∧
    latticeRadius (z - x) + m ≤ surround (a + c) := by
  have h₁ := (Nat.cast_le (α := ℝ)).mpr hm
  have h₂ := p.depth_le h.second
  have h₃ := surround_lower (a + c)
  constructor
  · exact_mod_cast (show (latticeRadius (y - x) : ℝ) + m ≤ surround (a + c) by
      linarith [h.first, h.second, h.bound])
  exact_mod_cast (show (latticeRadius (z - x) : ℝ) + m ≤ surround (a + c) by
    linarith [h.first, h.bound, h.next, radius_real_triangle z y x])

theorem centered (hh : A * a ≤ 2 * c) :
    ∃ r U : ℕ,
      ((depth A a = 1 ∧ r = 1 ∧ depth A c = 1 ∧ U = 1 ∧ depth A f = 1) ∨
        CenteredRule b x y z (depth A a) r (depth A c) U (depth A f)) ∧
      depth A a ≤ r ∧ (r : ℝ) ≤ L * depth A a ∧
      depth A c ≤ U ∧ (U : ℝ) ≤ L * depth A c := by
  have ha := h.first
  have hc := h.second
  have hv := add_nonneg ha hc
  have hlarge := p.large
  have hac : a ≤ c := by nlinarith
  rcases lt_or_ge f A with hf | hf
  · obtain ⟨ht, hs⟩ := h.tiny p hf
    refine ⟨1, 1, Or.inl ⟨ht, rfl, hs, rfl, depth_one hf⟩, ht.le, ?_, hs.le, ?_⟩
    · simpa only [ht, Nat.cast_one, mul_one] using p.one_le
    simpa only [hs, Nat.cast_one, mul_one] using p.one_le
  have hV := p.compare hc hv (le_add_of_nonneg_left ha) (by nlinarith)
  have htransfer := p.transfer hv hf h.span
  obtain ⟨hl, hr⟩ := h.cover p le_rfl
  have hy := (Nat.le_add_right _ _).trans hl
  rcases lt_or_ge c A with hw | hw
  · have ht := depth_one (hac.trans_lt hw)
    refine ⟨1, surround (a + c), Or.inr ⟨surround_large _, hy, hr, htransfer,
      Or.inl ⟨ht, rfl, depth_one hw⟩⟩, ht.le, ?_, hV⟩
    simpa only [ht, Nat.cast_one, mul_one] using p.one_le
  have hsep := p.transfer ha hw (hh.trans (by linarith))
  have ht : surround a ≤ depth A c := (Nat.le_mul_of_pos_left _ (by
    have hb := p.positive
    omega : 0 < b)).trans hsep
  have hya : (latticeRadius (y - x) : ℝ) ≤ depth A c := by
    exact_mod_cast (Nat.le_add_right _ _).trans (h.inner.right.trans ht)
  have htri := radius_real_triangle z x y
  rw [radius_symm x y] at htri
  have hz : 2 * depth A c ≤ latticeRadius (z - x) := by
    exact_mod_cast (show 2 * (depth A c : ℝ) ≤ latticeRadius (z - x) by
      linarith [(p.big hw).2.1, h.last])
  obtain ⟨ht₀, ht₁⟩ := p.compare_self ha
  exact ⟨surround a, surround (a + c), Or.inr ⟨surround_large _, hy, hr, htransfer,
    Or.inr ⟨h.inner, hsep, hz⟩⟩, ht₀, ht₁, hV⟩

theorem raw (hh : c ≤ 2 * (A + 1) * a) :
    ∃ U : ℕ,
      ((depth A a = 1 ∧ depth A (min a c) = 1 ∧ U = 1 ∧ depth A f = 1) ∨
        RawRule b x y z (depth A a) (depth A (min a c)) U (depth A f)) ∧
      depth A a ≤ U ∧ (U : ℝ) ≤ L * depth A a := by
  have ha := h.first
  have hc := h.second
  have hv := add_nonneg ha hc
  have hlarge := p.large
  have hma := p.depth_mono (min_le_left a c)
  have hmc := p.depth_mono (min_le_right a c)
  rcases lt_or_ge f A with hf | hf
  · obtain ⟨ht, _⟩ := h.tiny p hf
    have hm : depth A (min a c) = 1 := by have := p.positive_depth (min a c); omega
    refine ⟨1, Or.inl ⟨ht, hm, rfl, depth_one hf⟩, ht.le, ?_⟩
    simpa only [ht, Nat.cast_one, mul_one] using p.one_le
  have hV := p.compare ha hv (le_add_of_nonneg_right hc) (by nlinarith)
  obtain ⟨hy, hz⟩ := h.cover p hmc
  refine ⟨surround (a + c), Or.inr ⟨surround_large _, hy, hz, p.transfer hv hf h.span, ?_⟩, hV⟩
  rcases lt_or_ge a A with hw | hw
  · have ht := depth_one hw
    exact Or.inl ⟨ht, by have := p.positive_depth (min a c); omega⟩
  have hma' := Nat.cast_le (α := ℝ) |>.mpr hma
  have ht := (p.big hw).2.1
  refine Or.inr ⟨(p.big hw).1, ?_, ?_, ?_⟩
  · exact_mod_cast (show (depth A a : ℝ) + depth A (min a c) ≤ latticeRadius (y - x) by
      linarith [h.lower])
  · exact_mod_cast (show (depth A a : ℝ) + depth A (min a c) ≤ latticeRadius (z - x) by
      linarith [h.near])
  rcases lt_or_ge (min a c) A with hm | hm
  · exact Or.inl (depth_one hm)
  refine Or.inr ⟨p.positive_depth _, ?_⟩
  exact_mod_cast (show 2 * (depth A (min a c) : ℝ) ≤ latticeRadius (z - y) by
    linarith [h.last, min_le_right a c, (p.big hm).2.1])

end Triple

namespace Layout

variable {X : Type*} {b N s : ℕ} {L f : ℝ} {g : Geometry} {p : X → Site}
    [PseudoMetricSpace X] {y : Fin 3 → X} {d w : Fin N} (h : Layout b L g s p)
include h

theorem triple (hd : g.s.bin d (dist (y 0) (y 1)))
    (hw : g.s.bin w (dist (y 1) (y 2)))
    (hj : dist (y 0) (y 1) ≤ dist (y 0) (y 2)) (hfar : g.A * span y 0 1 2 ≤ f) :
    Triple g.A (g.s.width d * s) (g.s.width w * s) (f * s)
      (p (y 0)) (p (y 1)) (p (y 2)) := by
  obtain ⟨h₁, h₂⟩ := h.bin hd
  obtain ⟨h₃, h₄⟩ := h.bin hw
  refine ⟨mul_nonneg (g.s.width_pos d).le (Nat.cast_nonneg _),
    mul_nonneg (g.s.width_pos w).le (Nat.cast_nonneg _), ?_,
    h₂, h₄, h₁, ?_, h₃, h.inner hd⟩
  · have hp : g.s.width d + g.s.width w ≤ 4 * span y 0 1 2 := by
      unfold span
      linarith [hd.1, hw.1, le_max_left (dist (y 0) (y 1)) (dist (y 1) (y 2)),
        le_max_right (dist (y 0) (y 1)) (dist (y 1) (y 2))]
    have hk : g.A * (g.s.width d + g.s.width w) ≤ 4 * f := by
      linarith [mul_le_mul_of_nonneg_left hp g.A_pos.le]
    linarith [mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg s (α := ℝ))]
  linarith [h.lower (y 0) (y 2),
    mul_le_mul_of_nonneg_right (hd.1.le.trans hj) (Nat.cast_nonneg s (α := ℝ))]

omit h in
theorem obstruction (hi : ¬g.isolated y 0 1) (hc : g.small (dist (y 0) (y 1)))
    (hd : g.s.bin d (dist (y 0) (y 1))) (hw : g.s.bin w (dist (y 1) (y 2))) :
    g.s.width w ≤ 2 * (g.A + 1) * g.s.width d := by
  obtain ⟨k, hk, hk', h⟩ := g.third_close (by decide) hc hi
  have he : k = 2 := by fin_cases k <;> first | rfl | exact (hk rfl).elim | exact (hk' rfl).elim
  subst k
  linarith [hw.1, mul_le_mul_of_nonneg_left hd.2 (show 0 ≤ g.A + 1 by linarith [g.large])]

theorem min_fit (hd : g.s.bin d (dist (y 0) (y 1))) (hw : g.s.bin w (dist (y 1) (y 2)))
    (hi : ¬g.isolated y 0 1) (hc : g.small (dist (y 0) (y 1))) :
    Fits L s (g.s.width w) (depth g.A (min (g.s.width d * s) (g.s.width w * s))) := by
  have ha := h.plan.large
  have hs := h.pos
  have hp := g.s.width_pos d
  have hp' := g.s.width_pos w
  refine h.plan.fits hp' h.size ((min_le_right _ _).trans
    (mul_le_of_le_one_left hs.le ((width_le _ _).trans g.s.small))) ?_
  rw [mul_min_of_nonneg _ _ (by nlinarith : 0 ≤ g.A * (g.A + 1))]
  refine le_min ?_ (le_mul_of_one_le_left (by positivity) (by nlinarith))
  have hv := obstruction hi hc hd hw
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hv.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hp.le)) hs.le

end Layout
end StressTensor.Affine.Collision
end
