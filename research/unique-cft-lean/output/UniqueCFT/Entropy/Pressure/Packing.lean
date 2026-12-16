module

public import UniqueCFT.Entropy.Pressure.Translation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Packing translated probes into a common test

The matrix probes need not commute with one another. Their translated
profiles have disjoint supports. Use additivity on one common rectangle,
then divide by the number of copies before removing its end correction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra Set Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Profile → VonNeumannAlgebra H} {X : VonNeumannAlgebra H}
    {S : System H} {f : Profile} {L A B C a : ℝ}

theorem Direction.sum_all {ι : Type*} (s : Finset ι) (p : ι → Profile)
    (h : ∀ i, Direction (p i)) : Direction (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Direction.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Family.sum (v : Family Ω M X) (ht : SequenceTransfer Ω) (hx : Approximable X)
    {ι : Type*} (s : Finset ι) (p : ι → Profile) (h : ∀ i, Direction (p i)) :
    total Ω M X 0 (∑ i ∈ s, p i) = ∑ i ∈ s, total Ω M X 0 (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul, ENNReal.ofReal_zero, zero_mul] using
      v.scale Direction.zero Direction.one (le_refl (0 : ℝ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      v.add ht hx Direction.zero (h i) (Direction.sum_all s p h), ih]

private theorem separated (hL : 0 < L) (h : ∀ x, f x ≠ 0 → x ∈ Ioo a (a+L))
    {x : ℝ} {i j : ℕ} (hl : i < j) (hi : f (i*L+x) ≠ 0) (hj : f (j*L+x) ≠ 0) :
    False := by
  have hh : (i:ℝ)+1 ≤ j := by exact_mod_cast hl
  linarith only [mul_le_mul_of_nonneg_right hh hL.le, (h _ hi).1, (h _ hj).2]

theorem translate_sum_le (hL : 0 < L) (h : ∀ x, f x ≠ 0 → x ∈ Ioo a (a+L))
    (hC : 0 ≤ C) (hb : ∀ x, f x ≤ C) (n : ℕ) :
    (∑ i ∈ Finset.range n, translate (i*L) f) ≤ C • (1 : Profile) := by
  intro x
  simp only [Finset.sum_apply, translate, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
  by_cases he : ∃ i ∈ Finset.range n, f (i*L+x) ≠ 0
  · obtain ⟨i,hi,hx⟩ := he
    rw [Finset.sum_eq_single_of_mem i hi]
    · exact hb _
    · intro j _ hji
      by_contra hy
      rcases lt_or_gt_of_ne hji with hj | hj
      · exact separated hL h hj hy hx
      · exact separated hL h hj hx hy
  · push Not at he
    rwa [Finset.sum_eq_zero he]

theorem linear_cap {P : ℝ≥0∞}
    (h : ∀ᶠ n : ℕ in atTop, n • P ≤ ENNReal.ofReal (n*A+B)) : P ≤ ENNReal.ofReal A := by
  have ht : Tendsto (fun n : ℕ => B/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := ENNReal.tendsto_ofReal (ht.const_add A)
  rw [add_zero] at hu
  apply ge_of_tendsto hu
  filter_upwards [h,eventually_gt_atTop (0 : ℕ)] with n hn hp
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hn').ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul hn'.le, mul_add, mul_div_cancel₀ _ hn'.ne', ENNReal.ofReal_natCast]
  rwa [← nsmul_eq_mul]

/-- A uniform linear bound on the pressure of the constant direction in
a common testing rectangle. The additive overhead can depend on the
initial matrix probe and the horizontal spacing. -/
structure Rows (S : System H) (X : VonNeumannAlgebra H) (A : ℝ) where
  seq : ℕ → VonNeumannAlgebra H
  matrices : Matrices atTop seq X
  row : ∀ i (L : ℝ), 0 < L → ∃ B : ℝ, ∀ᶠ n : ℕ in atTop,
    ∃ Y ≤ X, Approximable Y ∧
      (∀ j ∈ Finset.range n, conjugate (S.weyl.op (-(j*L)) 0) (seq i) ≤ Y) ∧
      total S.modular.vacuum S.net.cut Y 0 1 ≤ ENNReal.ofReal (n*(A*L)+B)

namespace Rows

variable (d : Rows S X A) (hΩ : ‖S.modular.vacuum‖ = 1)
    (v : Family S.modular.vacuum S.net.cut X) (ht : SequenceTransfer S.modular.vacuum)

include d hΩ v ht

theorem probe_bound (hf : Direction f) (hL : 0 < L)
    (h : ∀ x, f x ≠ 0 → x ∈ Ioo a (a+L)) (hC : 0 ≤ C) (hb : ∀ x, f x ≤ C) (i : ℕ) :
    first (observe S.modular.vacuum S.net.cut (d.seq i)) 0 f ≤ ENNReal.ofReal (C*(A*L)) := by
  obtain ⟨B,hB⟩ := d.row i L hL
  apply linear_cap (B := C*B)
  filter_upwards [hB] with n hn
  obtain ⟨Y,hY,hy,hj,hu⟩ := hn
  let w := v.restrict hY
  let p (j : ℕ) := translate (j*L) f
  have hp (j : ℕ) : Direction (p j) := hf.translate _
  have hi (j : ℕ) (hj' : j ∈ Finset.range n) :
      first (observe S.modular.vacuum S.net.cut (d.seq i)) 0 f ≤
        total S.modular.vacuum S.net.cut Y 0 (p j) := by
    rw [← horizontal_detector hΩ (j*L)]
    exact first_le_total ((d.matrices.factor i).conjugate _) (hj _ hj')
  have hm := Finset.sum_le_sum hi
  rw [Finset.sum_const, Finset.card_range, ← w.sum ht hy _ p hp] at hm
  refine hm.trans ((w.mono Direction.zero (Direction.sum_all _ p hp) (Direction.one.scale hC)
    (translate_sum_le hL h hC hb n)).trans ?_)
  rw [w.scale Direction.zero Direction.one hC]
  apply (mul_le_mul_right hu (ENNReal.ofReal C)).trans
  rw [← ENNReal.ofReal_mul hC, show C*((n:ℝ)*(A*L)+B) = n*(C*(A*L))+C*B by ring]

theorem bound (hf : Direction f) (hL : 0 < L)
    (h : ∀ x, f x ≠ 0 → x ∈ Ioo a (a+L)) (hC : 0 ≤ C) (hb : ∀ x, f x ≤ C) :
    total S.modular.vacuum S.net.cut X 0 f ≤ ENNReal.ofReal (C*(A*L)) :=
  le_of_tendsto (v.recover ht d.matrices Direction.zero hf)
    (Eventually.of_forall (d.probe_bound hΩ v ht hf hL h hC hb))

end Rows
end UniqueCFT.Entropy.Pressure
end
