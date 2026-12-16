module

public import UniqueCFT.Entropy.Planar.Matrix.Layout

/-! Two kinds of contractions in the assembled matrix system. Repeating
an old matrix entry across all blocks reproduces that entry on the
leading columns. A block mask reproduces a resolved binary test there. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableMatrix.Atoms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {d : CountableMatrix S}
    {B : Type} [Fintype B] [Nonempty B] [DecidableEq B] {k : ℕ} [NeZero k]
    (u : d.Atoms B)

/-- One old matrix entry, identically repeated inside each new block. -/
def copy (i j : Fin k) : Op H := ∑ b, u.entry (b,i) (b,j)

theorem copy_star (i j : Fin k) : star (u.copy i j) = u.copy j i := by
  simp only [copy, star_sum, u.entry_star]

theorem copy_mul (i j l : Fin k) : u.copy i j * u.copy j l = u.copy i l := by
  rw [copy, copy, copy, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.mul_sum, Finset.sum_eq_single b]
  · rw [u.entry_mul, ite_eq_left rfl]
  · intro a _ ha
    rw [u.entry_mul, ite_eq_right (fun h => ha (congrArg Prod.fst h.symm))]
  · simp

theorem copy_norm (i j : Fin k) : ‖u.copy i j‖ ≤ 1 := by
  apply norm_of_partial
  rw [u.copy_star, u.copy_mul, u.copy_mul]

theorem copy_column (i j t : Fin k) :
    u.copy i j * d.e t t = d.e i j * d.e t t := by
  simp only [copy, Finset.sum_mul, u.entry_column, d.mul_unit, Fin.val_inj]
  by_cases h : j = t
  · simp only [h, ite_true, ← Finset.sum_mul, u.total, one_mul]
  · simp only [h, ite_false, Finset.sum_const_zero]

/-- Projection onto one new block, across all repetitions. -/
def block (k : ℕ) [NeZero k] (b : B) : Op H := ∑ i : Fin k, u.entry (b,i) (b,i)

theorem block_star (k : ℕ) [NeZero k] (b : B) : star (u.block k b) = u.block k b := by
  simp only [block, star_sum, u.entry_star]

theorem block_mul (k : ℕ) [NeZero k] (b m : B) :
    u.block k b * u.block k m = if b = m then u.block k b else 0 := by
  by_cases h : b = m
  · subst m
    rw [ite_eq_left rfl, block, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · rw [u.entry_mul, ite_eq_left rfl]
    · intro j _ hj
      rw [u.entry_mul, ite_eq_right (fun he => hj (congrArg Prod.snd he.symm))]
    · simp
  · rw [ite_eq_right h, block, block, Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [u.entry_mul, ite_eq_right (fun he => h (congrArg Prod.fst he))]

theorem block_column (b : B) (t : Fin k) : u.block k b * d.e t t = u.q b * d.e t t := by
  simp only [block, Finset.sum_mul, u.entry_column, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- A union of the blocks selected by a binary test. -/
def mask (k : ℕ) [NeZero k] (f : B → Bool) : Op H :=
  ∑ b ∈ Finset.univ.filter (fun b => f b), u.block k b

theorem mask_proj (k : ℕ) [NeZero k] (f : B → Bool) : IsStarProjection (u.mask k f) := by
  refine isStarProjection_iff'.mpr ⟨?_, ?_⟩
  · rw [mask, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem b hb, u.block_mul, ite_eq_left rfl]
    intro m _ hm
    rw [u.block_mul, ite_eq_right hm.symm]
  · simp only [mask, star_sum, u.block_star]

theorem mask_column {l : ℕ} {f : B → Bool}
    (hf : ∀ b, d.p l * u.q b = if f b then u.q b else 0) (t : Fin k) :
    u.mask k f * d.e t t = d.p l * d.e t t := by
  have he : (∑ b ∈ Finset.univ.filter (fun b => f b), u.q b) = d.p l := by
    rw [Finset.sum_filter]
    simp_rw [← hf]
    rw [← Finset.mul_sum, u.total, mul_one]
  rw [mask, Finset.sum_mul]
  simp only [u.block_column, ← Finset.sum_mul, he]

end UniqueCFT.Entropy.Planar.CountableMatrix.Atoms
end
