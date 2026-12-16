module

public import UniqueCFT.Entropy.WordCompression
public import UniqueCFT.Entropy.WordUnitary

/-!
# Exchanging a fixed factor with an ancillary matrix

The matrix with entries `Eⱼᵢ` is a self-adjoint unitary. In the enlarged
representation it takes the coordinate algebra exactly to the diagonal
copy of the selected test factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F X : VonNeumannAlgebra H} {n : ℕ} {Ω : H} (e : Chart F n)

def exchange : Space (Fin n) H →L[ℂ] Space (Fin n) H :=
  blocks (fun i j => e.unit j i)

theorem exchange_star : star (exchange e) = exchange e := by
  apply entry_ext
  intro i j
  rw [entry_star, exchange, entry_blocks, entry_blocks, e.unit_star]

theorem exchange_sq : exchange e * exchange e = 1 := by
  apply entry_ext
  intro i j
  have he : entry (1 : Space (Fin n) H →L[ℂ] Space (Fin n) H) i j =
      if i = j then 1 else 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [entry_apply, one_apply_eq_self, put_apply]
    split <;> rfl
  rw [entry_mul, he]
  by_cases h : i = j
  · subst j
    simp [exchange, entry_blocks, e.unit_mul, e.sum_diag]
  · simp [exchange, entry_blocks, e.unit_mul, h]

def swap : unitary (Space (Fin n) H →L[ℂ] Space (Fin n) H) :=
  ⟨exchange e, Unitary.mem_iff.mpr
    ⟨by rw [exchange_star, exchange_sq], by rw [exchange_star, exchange_sq]⟩⟩

theorem exchange_scalar (M : Matrix (Fin n) (Fin n) ℂ) :
    scalarBlocks H M * exchange e = exchange e * diag (Fin n) (e.rep M) := by
  apply entry_ext
  intro i j
  rw [entry_mul, right]
  simp only [scalarBlocks, exchange, entry_blocks, smul_mul_assoc, one_mul]
  calc
    _ = ∑ k, e.unit j i * e.rep M * e.unit k k := by simp only [e.corner]
    _ = _ := by rw [← Finset.mul_sum, e.sum_diag, mul_one]

theorem exchange_forward (M : Matrix (Fin n) (Fin n) ℂ) :
    (motion (swap e)).conjStarAlgEquiv (scalarBlocks H M) = diag (Fin n) (e.rep M) := by
  rw [motion_forward]
  change exchange e * scalarBlocks H M * star (exchange e) = _
  rw [exchange_star, mul_assoc, exchange_scalar, ← mul_assoc, exchange_sq, one_mul]

variable [NeZero n]

theorem exchange_mem (hf : F ≤ X) : (swap e).val ∈ ampli (Fin n) X :=
  blocks_mem fun i j => hf (e.unit_mem j i)

theorem exchange_ancilla (hΩ : ‖Ω‖ = 1) :
    conjugate (motion (swap e)) (ancilla (Fin n) H) = lift (Fin n) F := by
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_conjugate, mem_lift]
  constructor
  · intro hx
    obtain ⟨M, hM⟩ := (ancillaChart (n := n) hΩ).surjective ⟨_, hx⟩
    have he : scalarBlocks H M = (motion (swap e)).conjStarAlgEquiv.symm x :=
      congrArg (fun y : (ancilla (Fin n) H).toStarSubalgebra => y.val) hM
    refine ⟨_, e.rep_mem M, ?_⟩
    rw [← exchange_forward, he, StarAlgEquiv.apply_symm_apply]
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨M, hM⟩ := e.surjective ⟨a, ha⟩
    have he : e.rep M = a := congrArg (fun y : F.toStarSubalgebra => y.val) hM
    rw [← he, ← exchange_forward, StarAlgEquiv.symm_apply_apply]
    exact scalarBlocks_mem _

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
