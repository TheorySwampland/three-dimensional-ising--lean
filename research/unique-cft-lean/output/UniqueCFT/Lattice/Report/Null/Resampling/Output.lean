module

public import UniqueCFT.Lattice.Report.Null.Resampling.Action
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A near probe costs the supremum of the resampled output. A far
probe costs an arbitrarily small multiple of a fixed higher input
seminorm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Resampling

open QFTModel.Ising3D
open scoped Classical

variable {Y : Type} [Fintype Y] {M : Row Y} {r C : ℝ} {d : ℕ}

theorem VariationBound.weighted (h : VariationBound M r d C) (N p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (f : ↥(localized Y)) (B : ℝ), 0 ≤ B →
      (∀ x, |action M k f.val x| ≤ B) → ∀ z : Probe Y,
      (1+(k:ℝ))^N * (z.weight^p * |z.read (action M k f.val)|) ≤
        2^(p+1) * ((1+(k:ℝ))^(N+p) * B) + D * gauge (d+N+p) f := by
  obtain ⟨D,hD,hd⟩ := h.far (d+N+p)
  refine ⟨D,hD,fun k f B hB hb z => ?_⟩
  have hn : 0 ≤ D * gauge (d+N+p) f := mul_nonneg hD (apply_nonneg _ _)
  have near (h₁ : z.weight ≤ 2*(1+(k:ℝ))) (h₂ : |z.read (action M k f.val)| ≤ 2*B) :
      (1+(k:ℝ))^N * (z.weight^p * |z.read (action M k f.val)|) ≤
        2^(p+1) * ((1+(k:ℝ))^(N+p) * B) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ z.positive.le h₁ p) h₂
      (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_pow,pow_succ,pow_add]
    ring
  cases z with
  | point x =>
    apply le_trans _ (le_add_of_nonneg_right hn)
    exact near (by simp only [Probe.weight]; linarith [Nat.cast_nonneg (α := ℝ) k])
      ((hb x).trans (by linarith only [hB]))
  | variation m x y hxy =>
    rcases le_total m (2*k) with hm|hm
    · apply le_trans _ (le_add_of_nonneg_right hn)
      refine near ?_ ?_
      · simp only [Probe.weight]
        have hh : (m:ℝ) ≤ 2*k := by exact_mod_cast hm
        linarith only [hh]
      rw [Probe.variation_apply]
      exact (abs_sub _ _).trans ((add_le_add (hb x) (hb y)).trans_eq (two_mul _).symm)
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply le_of_mul_le_mul_left _ (show 0 < (1+(k:ℝ))^d by positivity)
    rw [Probe.variation_apply,Probe.weight,←mul_assoc,←pow_add,←mul_assoc]
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (Nat.cast_le.mpr (show k ≤ m by omega)) _) (d+N))
          (by positivity)) (abs_nonneg _)).trans ?_
    rw [←pow_add]
    exact (hd k m hm x y hxy f).trans_eq (by ring)

theorem VariationBound.polynomial (h : VariationBound M r d C) (p : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (k : ℕ) (f : ↥(localized Y)) (z : Probe Y),
      z.weight^p * |z.read (action M k f.val)| ≤
        D * (1+(k:ℝ))^(p+d) * gauge (d+p) f := by
  obtain ⟨D,hD,hd⟩ := h.weighted 0 p
  have := h.pos
  refine ⟨2^(p+1)*C+D,by positivity,fun k f z => ?_⟩
  have hg : 0 ≤ gauge (d+p) f := apply_nonneg _ _
  have hh := hd k f _ (by positivity) (h.bound (d+p) k f) z
  simp only [pow_zero,one_mul,zero_add,add_zero] at hh
  refine hh.trans ?_
  have hx := le_mul_of_one_le_right (mul_nonneg hD hg)
    (one_le_pow₀ (show (1:ℝ) ≤ 1 + (k:ℝ) by simp) (n := p+d))
  rw [pow_add] at hx
  rw [pow_add _ p d]
  linarith only [hx]

theorem VariationBound.localized (h : VariationBound M r d C) (k : ℕ) (f : ↥(localized Y)) :
    action M k f.val ∈ Null.localized Y := by
  intro p
  obtain ⟨D,hD,hd⟩ := h.polynomial p
  exact ⟨_,mul_nonneg (mul_nonneg hD (by positivity)) (apply_nonneg _ _),hd k f⟩

end UniqueCFT.Report.Null.Resampling
end
