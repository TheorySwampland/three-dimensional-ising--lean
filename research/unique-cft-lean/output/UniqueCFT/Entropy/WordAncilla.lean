module

public import UniqueCFT.Entropy.WordEntry
public import UniqueCFT.Entropy.WordRay

/-!
# A finite ancillary matrix algebra

On the direct sum the commutant of all diagonal operators consists of
scalar matrix entries. For a subalgebra acting diagonally the join with
this ancillary factor consists of matrices over that subalgebra.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

open InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : VonNeumannAlgebra H} {Ω : H} {n : ℕ}

def full (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' :=
    Set.Subset.antisymm (fun _ _ => trivial) Set.subset_centralizer_centralizer

def ancilla (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    VonNeumannAlgebra (Space ι H) := (lift ι (full H)).commutant

theorem apart_ancilla (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : VonNeumannAlgebra H) : Apart (lift ι A) (ancilla ι H) := by
  rw [Apart, ancilla, VonNeumannAlgebra.commutant_commutant]
  exact lift_mono ι (fun _ _ => trivial)

theorem matrixUnit_mem (i j : ι) : (matrixUnit i j : Space ι H →L[ℂ] Space ι H) ∈ ancilla ι H := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  rintro V ⟨a, _, rfl⟩
  exact (matrixUnit_commute _ _ _).symm

theorem entry_scalar (hΩ : ‖Ω‖ = 1) {V : Space ι H →L[ℂ] Space ι H}
    (hV : V ∈ ancilla ι H) (i j : ι) :
    expect Ω (entry V i j) • (1 : H →L[ℂ] H) = entry V i j := by
  apply ContinuousLinearMap.ext
  intro x
  let a := rankOne ℂ x Ω
  have he := VonNeumannAlgebra.mem_commutant_iff.mp hV _ (diag_mem ι (a := a) (by trivial))
  have hh : a * entry V i j = entry V i j * a := by rw [← left, ← right, he]
  have hv := DFunLike.congr_fun hh Ω
  simpa [a, rankOne_apply, mul_apply_eq_comp, expect_apply, inner_self_eq_norm_sq_to_K, hΩ] using hv

def scalarBlocks (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : Matrix ι ι ℂ) : Space ι H →L[ℂ] Space ι H :=
  blocks fun i j => M i j • (1 : H →L[ℂ] H)

theorem scalarBlocks_mem (M : Matrix ι ι ℂ) : scalarBlocks H M ∈ ancilla ι H := by
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  rintro V ⟨a, _, rfl⟩
  apply entry_ext
  intro i j
  rw [left, right, scalarBlocks, entry_blocks, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

variable [NeZero n]

def ancillaChart (hΩ : ‖Ω‖ = 1) : Chart (ancilla (Fin n) H) n where
  toFun M := ⟨scalarBlocks H M, scalarBlocks_mem M⟩
  invFun V := Matrix.of fun i j => expect Ω (entry V.val i j)
  left_inv M := by
    ext i j
    change expect Ω (entry (blocks _) i j) = _
    rw [entry_blocks, map_smul, expect_apply, one_apply_eq_self, inner_self_eq_norm_sq_to_K, hΩ]
    simp
  right_inv V := by
    apply Subtype.ext
    apply entry_ext
    intro i j
    change entry (blocks _) i j = _
    rw [entry_blocks]
    exact entry_scalar hΩ V.property i j
  map_add' M N := by
    apply Subtype.ext
    apply entry_ext
    intro i j
    change entry (scalarBlocks H (M+N)) i j =
      entry (scalarBlocks H M) i j + entry (scalarBlocks H N) i j
    simp [scalarBlocks, entry_blocks, add_smul]
  map_mul' M N := by
    apply Subtype.ext
    apply entry_ext
    intro i j
    change entry (scalarBlocks H (M*N)) i j = entry (scalarBlocks H M * scalarBlocks H N) i j
    simp only [scalarBlocks, entry_mul, entry_blocks, Matrix.mul_apply, Finset.sum_smul,
      smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
  map_star' M := by
    apply Subtype.ext
    apply entry_ext
    intro i j
    change entry (scalarBlocks H (star M)) i j = entry (star (scalarBlocks H M)) i j
    rw [entry_star, scalarBlocks, scalarBlocks, entry_blocks, entry_blocks, star_smul, star_one]
    rfl
  map_smul' z M := by
    apply Subtype.ext
    apply entry_ext
    intro i j
    change entry (scalarBlocks H (z • M)) i j = z • entry (scalarBlocks H M) i j
    simp [scalarBlocks, entry_blocks, smul_smul]

theorem ancilla_factor (n : ℕ) [NeZero n] (hΩ : ‖Ω‖ = 1) : Factor (ancilla (Fin n) H) :=
  ⟨n, NeZero.ne n, ⟨ancillaChart hΩ⟩⟩

/-- The amplified algebra, including the independent ancillary system. -/
def ampli (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (A : VonNeumannAlgebra H) :=
  join (lift ι A) (ancilla ι H)

theorem blocks_mem {T : ι → ι → H →L[ℂ] H} (ht : ∀ i j, T i j ∈ A) :
    blocks T ∈ ampli ι A :=
  sum_mem fun i _ => sum_mem fun j _ => mul_mem
    (le_join_left _ _ (diag_mem ι (ht i j))) (le_join_right _ _ (matrixUnit_mem i j))

theorem entry_mem {V : Space ι H →L[ℂ] Space ι H} (hv : V ∈ ampli ι A) (i j : ι) :
    entry V i j ∈ A := by
  rw [← A.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro b hb
  have he : Apart A.commutant A := le_rfl
  have hs := ((lift_apart ι he).join_right (apart_ancilla ι A.commutant)) (diag_mem ι hb)
  have hc := VonNeumannAlgebra.mem_commutant_iff.mp hs V hv
  rw [← left, ← right, hc]

theorem ampli_apart (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (h : Apart A B) : Apart (ampli ι A) (lift ι B) :=
  (lift_apart ι h).join_left (apart_ancilla ι B).symm

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
