module

public import UniqueCFT.Lattice.Transfer.Joint
public import UniqueCFT.Entropy.Transfer.Exterior
public import UniqueCFT.Entropy.Transfer.Observation

/-! Joint use of a signed inner replacement in the infinite critical field. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Entropy Entropy.Transfer Mixing MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {A H B : Finset Site} {C ε : ℝ}

theorem joint_replacement (hs : Separates ν.val A H B) (hC : 0 < C)
    (ht : CrossRatioBound (pair ν.val H B) C)
    (F : SpinConfiguration → SpinConfiguration → ℝ)
    (hA : ∀ τ, SpinLocal A (F τ)) (hB : ∀ σ, SpinLocal B (fun τ => F τ σ))
    (hp : ∀ τ, ∀ g : Pattern H → ℝ, (∀ h, |g h| ≤ 1) →
      |∫ σ, F τ σ * g (readPattern H σ) ∂ν.val.toMeasure| ≤ ε) :
    |∫ σ, F σ σ ∂ν.val.toMeasure| ≤ C * ε := by
  let f := fun b a => F (extendSpin B b) (extendSpin A a)
  have he (σ : SpinConfiguration) :
      F σ σ = f (readPattern B σ) (readPattern A σ) := by
    exact ((hA _).factor _ |>.trans ((hB σ).factor σ)).symm
  simp_rw [he]
  rw [integral_test ν.val A B (fun a b => f b a)]
  apply hs.exterior_bound hC ht
  intro b g hg
  have he' (σ : SpinConfiguration) :
      F (extendSpin B b) σ = f b (readPattern A σ) := ((hA _).factor _).symm
  have hr := hp (extendSpin B b) g hg
  simp_rw [he'] at hr
  rw [integral_test ν.val A H (fun a h => f b a * g h)] at hr
  simpa only [mul_assoc] using hr

/-- A spherical separator chosen after fixing the blocks. The constant
does not depend on either endpoint alphabet or the number of pinned sites. -/
theorem exists_replacement_bound (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (d : ℕ) (C : ℝ), 1 ≤ d ∧ 1 ≤ C ∧
      ∀ (o : Site) (s R : ℕ), d ≤ R → s ≤ k * R → ∀ A B : Finset Site,
      (∀ i ∈ A, latticeRadius (i - o) < s) →
      (∀ j ∈ B, s + R ≤ latticeRadius (j - o)) →
      ∀ (F : SpinConfiguration → SpinConfiguration → ℝ) (ε : ℝ),
      (∀ τ, SpinLocal A (F τ)) → (∀ σ, SpinLocal B (fun τ => F τ σ)) →
      (∀ τ, ∀ g : Pattern (shell o s) → ℝ, (∀ h, |g h| ≤ 1) →
        |∫ σ, F τ σ * g (readPattern (shell o s) σ) ∂ν.val.toMeasure| ≤ ε) →
      |∫ σ, F σ σ ∂ν.val.toMeasure| ≤ C * ε := by
  obtain ⟨d, C, hd, hC, h⟩ := exists_pair_odds ν k hk
  refine ⟨d, C, hd, hC, ?_⟩
  intro o s R hR hs A B ha hb F ε hA hB hp
  have ht : CrossRatioBound (pair ν.val (shell o s) B) C := by
    apply h o R hR
    · intro i hi
      exact (mem_shell.mp hi).le.trans hs
    · intro i hi j hj
      have hdist := IsingI.Harnack.radius_triangle j i o
      rw [mem_shell.mp hi] at hdist
      have := hb j hj
      omega
  exact joint_replacement (ν := ν)
    (separates_shell ν ha (fun j hj => (Nat.le_add_right _ _).trans (hb j hj)))
    (zero_lt_one.trans_le hC) ht F hA hB hp

end UniqueCFT.Transfer
end
