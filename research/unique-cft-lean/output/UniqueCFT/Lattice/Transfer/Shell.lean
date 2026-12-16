module

public import UniqueCFT.Lattice.Transfer.Separation
public import UniqueCFT.Lattice.Transfer.Odds
public import IsingI.Harnack.Cut

/-!
# Critical Ising columns across a cubic surface

Only the bounded-test estimate remains as input to the column bound. The
separating identity and all odds constants are provided by the critical model.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Entropy Entropy.Transfer Mixing QFTModel.Ising3D IsingI
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate)

/-- All lattice spins on the boundary of an axis-aligned cube. -/
def shell (o : Site) (s : ℕ) : Finset Site :=
  (translate o (box s)).filter fun i => latticeRadius (i - o) = s

@[simp] theorem mem_shell {o i : Site} {s : ℕ} :
    i ∈ shell o s ↔ latticeRadius (i - o) = s := by
  rw [shell, Finset.mem_filter]
  exact ⟨And.right, fun he => ⟨Harnack.mem_cube.mpr he.le, he⟩⟩

theorem shell_boundary (o : Site) (s : ℕ) :
    Boundary {i | latticeRadius (i - o) < s} (shell o s) := by
  intro n i hi j hj
  change latticeRadius (i.val - o) < s at hi
  change ¬latticeRadius (j.val - o) < s at hj
  right
  rcases (not_lt.mp hj).eq_or_lt with he | hlt
  · exact Or.inl (mem_shell.mpr he.symm)
  · exact Or.inr (Harnack.cut o s i j hi hlt)

theorem separates_shell (ν : CriticalState) {o : Site} {s : ℕ} {A B : Finset Site}
    (ha : ∀ i ∈ A, latticeRadius (i - o) < s)
    (hb : ∀ j ∈ B, s ≤ latticeRadius (j - o)) :
    Separates ν.val A (shell o s) B :=
  (shell_boundary o s).separates ν ha (fun j hj => not_lt.mpr (hb j hj))

/-- Uniform comparison of the entire finite kernel with its first
observation, in every column of every distant finite record. -/
theorem exists_column_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧
      ∀ (o : Site) (s R : ℕ), d ≤ R → s ≤ k * R → ∀ A B : Finset Site,
      (∀ i ∈ A, latticeRadius (i - o) < s) →
      (∀ j ∈ B, s + R ≤ latticeRadius (j - o)) →
      ∀ {P : Type*} [Fintype P] (π : Pattern A → P) (ε : ℝ),
      TestBound (row (pair ν.val A B)) (pair ν.val A (shell o s)) π ε →
      ∀ b : Pattern B, columnError (row (pair ν.val A B)) π
        (fun a => density (pair ν.val A B) a b) ≤ 2 * C ^ 2 * ε := by
  obtain ⟨d, C, hd, hC, h⟩ := exists_pair_odds ν k hk
  refine ⟨d, C, hd, hC, ?_⟩
  intro o s R hR hs A B ha hb P _ π ε ht b
  have hh : CrossRatioBound (pair ν.val (shell o s) B) C := by
    apply h o R hR
    · intro i hi
      exact (mem_shell.mp hi).le.trans hs
    · intro i hi j hj
      have hdist := Harnack.radius_triangle j i o
      rw [mem_shell.mp hi] at hdist
      have := hb j hj
      omega
  exact (separates_shell ν ha (fun j hj =>
    (Nat.le_add_right _ _).trans (hb j hj))).column_error_le
      (zero_lt_one.trans_le hC) hh ht b

end UniqueCFT.Transfer
end
