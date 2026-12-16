module

public import UniqueCFT.Lattice.Transfer.Shell
public import UniqueCFT.Entropy.Transfer.Joint

/-! The two-sided error bound on actual critical spin records. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Entropy Entropy.Transfer Mixing QFTModel.Ising3D IsingI
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {A H B : Finset Site}

theorem reverse_separation {ν : CriticalState} (h : Separates ν.val A H B) :
    Separates ν.val B H A := by
  intro b y a
  rw [pair_comm ν.val b y, pair_comm ν.val y a, mul_comm (pair ν.val H B _ _), ← h a y b]
  unfold triple
  rw [Set.inter_comm (cylinder b)]

/-- One odds constant works for both directions since the separator is
bounded, regardless of the size or shape of the exterior block. -/
theorem exists_joint_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧
      ∀ (o : Site) (s R : ℕ), d ≤ R → s ≤ k * R → ∀ A B : Finset Site,
      (∀ i ∈ A, latticeRadius (i - o) + R ≤ s) →
      (∀ j ∈ B, s + R ≤ latticeRadius (j - o)) →
      CrossRatioBound (pair ν.val A B) C ∧
      ∀ {P Q : Type*} [Fintype P] [Fintype Q] (π : Pattern A → P) (σ : Pattern B → Q) (ε : ℝ),
      TestBound (row (pair ν.val A B)) (pair ν.val A (shell o s)) π ε →
      TestBound (row (pair ν.val B A)) (pair ν.val B (shell o s)) σ ε →
      jointError (pair ν.val A B) π σ ≤ 4 * C ^ 2 * ε := by
  obtain ⟨d, C, hd, hC, h⟩ := exists_pair_odds ν k hk
  refine ⟨d, C, hd, hC, ?_⟩
  intro o s R hR hs A B ha hb
  have hsep := separates_shell ν (o := o) (s := s) (A := A) (B := B)
    (fun i hi => by have := ha i hi; omega) (fun j hj => by have := hb j hj; omega)
  have hrad : ∀ i ∈ shell o s, latticeRadius (i - o) ≤ k * R :=
    fun i hi => (mem_shell.mp hi).le.trans hs
  have hB : CrossRatioBound (pair ν.val (shell o s) B) C := by
    apply h o R hR _ _ hrad
    intro i hi j hj
    have ht := Harnack.radius_triangle j i o
    rw [mem_shell.mp hi] at ht
    have := hb j hj
    omega
  have hA : CrossRatioBound (pair ν.val (shell o s) A) C := by
    apply h o R hR _ _ hrad
    intro i hi j hj
    have ht := Harnack.radius_triangle i j o
    rw [mem_shell.mp hi, Harnack.radius_symm i j] at ht
    have := ha j hj
    omega
  refine ⟨hsep.markov.odds (pair_nonneg ν.val) (pair_nonneg ν.val) hB, ?_⟩
  intro P Q _ _ π σ ε hπ hσ
  have he : transpose (pair ν.val A B) = pair ν.val B A :=
    funext fun b => funext fun a => pair_comm ν.val a b
  rw [show 4 * C ^ 2 * ε = 2 * C ^ 2 * ε + 2 * C ^ 2 * ε by ring]
  refine jointError_le (pair_nonneg ν.val) (sum_pair ν.val A B)
    (hsep.column_error_le (zero_lt_one.trans_le hC) hB hπ) ?_
  rw [he]
  exact (reverse_separation hsep).column_error_le (zero_lt_one.trans_le hC) hA hσ

end UniqueCFT.Transfer
end
