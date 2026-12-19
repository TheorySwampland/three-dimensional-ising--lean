module

public import StressTensor.IsingIII.Fluctuation.Move

/-! Geometry shared by the nearest-neighbour energy and the one-ring
stress tensor. A change within one step of a chosen site can only affect
terms based within two steps of that site. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Fluctuation

open QFTModel.Ising3D

/-- Closed lattice cube of radius one in the coordinate metric. -/
def close (x y : Site) : Prop := ∀ i, |y i - x i| ≤ 1

/-- Possible anchors of a one-ring term affected by the block at `p`. -/
def near (p x : Site) : Prop := ∀ i, |x i - p i| ≤ 2

/-- Separation of block centers, expressed in lattice units. -/
def apart (p q : Site) : Prop := ∃ i, 4 < |p i - q i|

/-- The support of a local change. -/
def inside (p : Site) (S : Finset Site) : Prop := ∀ y ∈ S, close p y

variable {p q x y : Site} {S U : Finset Site}

theorem close_self (x : Site) : close x x := by simp [close]

theorem close_step (x : Site) (i : Fin 3) : close x (x + Pi.single i 1) := by
  intro j
  simp only [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
  split <;> decide

theorem close_face (x : Site) {i j : Fin 3} (hij : i ≠ j) :
    close x (x + Pi.single i 1 + Pi.single j 1) := by
  intro k
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp_all

theorem close.moves (h : close x y) (k : Fin 3) : inside x (moves x y k) := by
  intro z hz
  rcases mem_moves hz with rfl | rfl
  · exact close_self _
  · exact h

theorem apart.disjoint (hpq : apart p q) (x : Site) : ¬near p x ∨ ¬near q x := by
  obtain ⟨i, hi⟩ := hpq
  by_cases h : near p x
  · right
    intro h'
    apply not_le.mpr hi
    have h₁ := h i
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le (p i) (x i) (q i)).trans (add_le_add h₁ (h' i))
  exact Or.inl h

theorem outside (hS : inside p S) (hx : ¬near p x) (hy : close x y) : y ∉ S := by
  intro h
  apply hx
  intro i
  have h₂ := hy i
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le (x i) (y i) (p i)).trans (add_le_add h₂ (hS y h i))

/-- For a sum of local terms, disjointness of the affected anchors
implies exact invariance of the increment in a different block. -/
theorem local_difference {Ω : Type} (A B : Ω → Ω) (hAB : ∀ σ, A (B σ) = B (A σ))
    (f : Ω → ℝ) (h : (∀ σ, f (A σ) = f σ) ∨ (∀ σ, f (B σ) = f σ)) (σ : Ω) :
    f (B σ) - f (A (B σ)) = f σ - f (A σ) := by
  rcases h with h | h
  · rw [h, h, sub_self, sub_self]
  · rw [hAB, h, h]

end StressTensor.IsingIII.Fluctuation
end
