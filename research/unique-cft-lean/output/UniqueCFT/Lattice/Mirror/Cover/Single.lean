module

public import UniqueCFT.Lattice.Mirror.Cover.Sum

/-! A single spin one lattice step above the mirror lies on the first
shell. Passing to it only changes the fixed normalization constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror.Cover

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.BoxHit IsingI.Harnack Filter

theorem axial_mem_upperShell {N : ℕ} {i : Fin 3} {x : ↥(box N)}
    (hx : x.val = Pi.single i 1) : x ∈ upperShell N i 1 := by
  rw [mem_upperShell, hx]
  refine ⟨le_antisymm (Finset.sup_le ?_) ?_, by simp⟩
  · intro j _
    by_cases he : j = i <;> simp [he]
  · simpa using coord_bound (Pi.single i 1) i

variable {ν : CriticalState} {M : ℕ} {C D : ℝ}

theorem exists_disagree_single_of_estimate (hC : 0 < C) (hb : PatchBound ν M C)
    (hD : 0 < D) (hd : DifferenceEstimate ν D) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, 2 ≤ R → ∀ i : Fin 3,
      ∀ᶠ N : ℕ in atTop, ∀ x : ↥(box N), x.val = Pi.single i 1 →
        disagree (foldedBox N i) {x} (upperShell N i R) ≤
          B * Real.sqrt (density ν R) / (R : ℝ) := by
  obtain ⟨A, hA, ha⟩ := exists_disagree_shell_of_estimate hC hb hD hd
  have h₁ := density_pos ν (r := 1) one_pos
  refine ⟨A / Real.sqrt (density ν 1), by positivity, ?_⟩
  intro R hR i
  filter_upwards [ha 1 R one_pos (by omega) i] with N hN
  intro x hx
  have hs : ({x} : Finset ↥(box N)) ⊆ upperShell N i 1 :=
    Finset.singleton_subset_iff.mpr (axial_mem_upperShell hx)
  refine (disagree_mono _ hs (Finset.Subset.refl _)).trans (hN.trans_eq ?_)
  rw [Nat.cast_one, Real.sqrt_div (density_pos ν (by omega : 0 < R)).le]
  ring

end UniqueCFT.Mirror.Cover
end
