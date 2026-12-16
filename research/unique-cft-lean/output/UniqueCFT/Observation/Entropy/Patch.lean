module

public import UniqueCFT.Observation.Entropy.UpperLimit
import Mathlib.Tactic.Ring

/-! Piecewise changes in the observation parameters. The global path is
ordered first by dyadic distance and then by patch. The number of patches
and each patch's microscopic index family may be chosen separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter

/-- The core and the first outer annulus both have reference radius one. -/
def patchRadius (j : ℕ) : ℝ := (2 : ℝ) ^ (j - 1)

/-- Offset in the full deformation path of the first patch in a layer. -/
def patchOffset (n : ℕ → ℕ) (j : ℕ) : ℕ := ∑ a ∈ Finset.range j, n a

theorem patchRadius_ge_one (j : ℕ) : 1 ≤ patchRadius j :=
  one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)

/-- Including the core makes the geometric sum exactly the outer size. -/
theorem sum_patchRadius (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), patchRadius j = (2 : ℝ) ^ k := by
  induction k with
  | zero => simp [patchRadius]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show patchRadius (k + 1) = 2 ^ k by simp [patchRadius],
      pow_succ, mul_two]

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)}
variable {A C N M H h δ : ℝ}

namespace LimL2Bound

/-- A layer has at most C N³ patches. We retain the fractional power of
the parameter change and round the spatial scale up to its first power. -/
theorem patches (X : ℕ → ∀ i, Ω i → ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hH : 1 ≤ H) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hn : (m : ℝ) ≤ C * N ^ 3)
    (hp : ∀ t < m, LimL2Bound l Γ (fun i x => X (t + 1) i x - X t i x)
      (A * (H * h) ^ (1 - δ))) :
    LimL2Bound l Γ (fun i x => X m i x - X 0 i x)
      (C * A * N ^ 3 * H * h ^ (1 - δ)) := by
  refine (chain X (fun _ => A * (H * h) ^ (1 - δ)) m hp).mono ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Real.mul_rpow (zero_le_one.trans hH) hh]
  have hH' : H ^ (1 - δ) ≤ H :=
    (Real.rpow_le_rpow_of_exponent_le hH (sub_le_self _ hδ)).trans_eq (Real.rpow_one _)
  calc
    _ ≤ (C * N ^ 3) * (A * (H * h ^ (1 - δ))) :=
      mul_le_mul hn (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hH' (Real.rpow_nonneg hh _)) hA)
        (by have := zero_le_one.trans hH; positivity) ((Nat.cast_nonneg m).trans hn)
    _ = _ := by ring

/-- Local estimate (7). The input h is the distance between the two local
parameters, and may vanish. -/
theorem local_change (X : ℕ → ∀ i, Ω i → ℝ) (m : ℕ)
    (hA : 0 ≤ A) (hM : 1 ≤ M) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hn : (m : ℝ) ≤ C * M ^ 3)
    (hp : ∀ t < m, LimL2Bound l Γ (fun i x => X (t + 1) i x - X t i x)
      (A * (M ^ 2 * h) ^ (1 - δ))) :
    LimL2Bound l Γ (fun i x => X m i x - X 0 i x)
      (C * A * M ^ 5 * h ^ (1 - δ)) := by
  refine (patches X m hA (one_le_pow₀ hM) hh hδ hn hp).mono ?_
  exact le_of_eq (by ring)

/-- Global estimate (6). No factor logarithmic in L occurs because the
sum of the reference radii, including the core, is L itself. -/
theorem global_change (X : ℕ → ∀ i, Ω i → ℝ) (n : ℕ → ℕ) (k : ℕ)
    (hA : 0 ≤ A) (hN : 1 ≤ N) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    (hn : ∀ j ≤ k, (n j : ℝ) ≤ C * N ^ 3)
    (hp : ∀ j ≤ k, ∀ t < n j, LimL2Bound l Γ
      (fun i x => X (patchOffset n j + t + 1) i x - X (patchOffset n j + t) i x)
      (A * (N * patchRadius j * h) ^ (1 - δ))) :
    LimL2Bound l Γ (fun i x => X (patchOffset n (k + 1)) i x - X 0 i x)
      (C * A * N ^ 4 * (2 : ℝ) ^ k * h ^ (1 - δ)) := by
  have hstep : ∀ j < k + 1, LimL2Bound l Γ
      (fun i x => X (patchOffset n (j + 1)) i x - X (patchOffset n j) i x)
      (C * A * N ^ 3 * (N * patchRadius j) * h ^ (1 - δ)) := by
    intro j hj
    have hj' := Nat.le_of_lt_succ hj
    have hstep := patches (fun t => X (patchOffset n j + t)) (n j) hA
      (one_le_mul_of_one_le_of_one_le hN (patchRadius_ge_one j)) hh hδ (hn j hj')
      (fun t ht => by simpa only [Nat.add_assoc] using hp j hj' t ht)
    simpa only [patchOffset, Finset.sum_range_succ, Nat.add_zero] using hstep
  have hs := chain (fun j => X (patchOffset n j))
    (fun j => C * A * N ^ 3 * (N * patchRadius j) * h ^ (1 - δ)) (k + 1) hstep
  rw [show patchOffset n 0 = 0 by simp [patchOffset]] at hs
  refine hs.mono ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum, sum_patchRadius]
  exact le_of_eq (by ring)

end LimL2Bound
end UniqueCFT.Observation
end
