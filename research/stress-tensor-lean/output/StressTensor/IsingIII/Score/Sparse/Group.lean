module

public import StressTensor.IsingIII.Score.Sparse.Bit

/-! A sparse weight is a product of factors `1 - ∏ bit`. Each group
contains a whole number of signed axis orbits and the one-site
neighborhoods of all chosen spins are disjoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

def spaced (x y : Site) : Prop := ∃ i, 2 < |x i - y i|

/-- Geometry of all groups around a single anchor. -/
structure Layout (k : ℕ) (p : Site) (S : ℕ → Finset Site) : Prop where
  card : ∀ j, (S j).card = 6 * k
  separate : ∀ i j, ∀ x ∈ S i, ∀ y ∈ S j, i ≠ j ∨ x ≠ y → spaced x y
  away : ∀ i, ∀ x ∈ S i, ¬close p x
  bound : ∀ n i, i < n → ∀ x ∈ S i, ∀ y, close x y → y - p ∈ box (4 * (k * n + 1))

def factor (s : Finset Site) (σ : SpinConfiguration) : ℝ := 1 - ∏ x ∈ s, bit x σ

def weightOf (S : ℕ → Finset Site) (n : ℕ) (σ : SpinConfiguration) : ℝ :=
  ∏ j ∈ Finset.range n, factor (S j) σ

variable {k n : ℕ} {p x y : Site} {S : ℕ → Finset Site}

theorem spaced.disjoint (h : spaced x y) {z : Site} (hx : close x z) : ¬close y z := by
  obtain ⟨i, hi⟩ := h
  intro hy
  have h₁ := hx i
  rw [abs_sub_comm] at h₁
  exact hi.not_ge ((abs_sub_le (x i) (z i) (y i)).trans (add_le_add h₁ (hy i)))

theorem spaced.remote (h : spaced x y) : ¬close x y := by
  obtain ⟨i, hi⟩ := h
  intro hc
  have h₁ := hc i
  rw [abs_sub_comm] at h₁
  omega

theorem continuous_factor (s : Finset Site) : Continuous (factor s) :=
  continuous_const.sub (continuous_finsetProd s fun x _ => continuous_bit x)

theorem continuous_weightOf (S : ℕ → Finset Site) (n : ℕ) : Continuous (weightOf S n) :=
  continuous_finsetProd _ fun _ _ => continuous_factor _

theorem weightOf_nonneg (S : ℕ → Finset Site) (n : ℕ) (σ : SpinConfiguration) :
    0 ≤ weightOf S n σ := by
  refine Finset.prod_nonneg fun j _ => sub_nonneg.mpr ((le_abs_self _).trans ?_)
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun x _ => abs_bit_le x σ)

theorem Layout.locality (h : Layout k p S) {σ τ : SpinConfiguration}
    (ha : ∀ y, y - p ∈ box (4 * (k * n + 1)) → σ y = τ y) :
    weightOf S n σ = weightOf S n τ := by
  refine Finset.prod_congr rfl fun j hj => congrArg (1 - ·) ?_
  refine Finset.prod_congr rfl fun x hx => bit_local ?_
  exact fun y hy => ha y (h.bound n j (Finset.mem_range.mp hj) x hx y hy)

theorem Layout.flip (h : Layout k p S) (n : ℕ) (σ : SpinConfiguration) :
    weightOf S n (fun y => !(σ y)) = weightOf S n σ := by
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [factor, bit_flip, Finset.prod_neg, h.card, pow_mul]
  norm_num

end StressTensor.IsingIII.Score.Sparse
end
