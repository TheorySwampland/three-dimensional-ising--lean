module

public import UniqueCFT.Entropy.Planar.Matrix.Series
public import UniqueCFT.Entropy.Planar.Matrix.Atoms
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Rearrange the infinite repetition separately on each central atom.
On atom b, the first k old coordinates occupy block b of the first copy.
All atoms still carry the same matrix representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableMatrix.Atoms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {d : CountableMatrix S}
    {B : Type} [Fintype B] [Nonempty B] {k : ℕ} [NeZero k]

/-- Enumerate blocks so a prescribed atom is first. -/
def label (b : B) : B ≃ Fin (Fintype.card B) :=
  (Fintype.equivFin B).trans (Equiv.swap (Fintype.equivFin B b) 0)

@[simp] theorem label_self (b : B) : label b b = 0 := by simp [label]

/-- Reindex the countable matrix coordinates by copy, atom and column. -/
def layout (k : ℕ) [NeZero k] (b : B) : ℕ × (B × Fin k) ≃ ℕ :=
  (Equiv.prodAssoc ℕ B (Fin k)).symm.trans <|
    (Equiv.prodCongr (((Equiv.refl ℕ).prodCongr (label b)).trans
      (Nat.divModEquiv _).symm) (Equiv.refl (Fin k))).trans (Nat.divModEquiv k).symm

@[simp] theorem layout_first (b : B) (i : Fin k) : layout k b (0,b,i) = i.val := by
  simp [layout]

variable [DecidableEq B] (u : d.Atoms B)

/-- A single matrix unit, assembled from its restrictions to all atoms. -/
def entry (a c : B × Fin k) : Op H :=
  ∑ b, u.q b * d.toCountableUnits.repeated (layout k b) a c

theorem entry_mem (a c : B × Fin k) : u.entry a c ∈ S :=
  sum_mem fun b _ => mul_mem (u.mem b) (d.toCountableUnits.repeated_mem _ _ _)

theorem entry_star (a c : B × Fin k) : star (u.entry a c) = u.entry c a := by
  rw [entry, entry, star_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [star_mul, (u.proj b).isSelfAdjoint.star_eq, CountableUnits.repeated_star]
  exact (d.toCountableUnits.repeated_commute _ (u.central b) _ _).symm.eq

theorem entry_mul (a c i j : B × Fin k) :
    u.entry a c * u.entry i j = if c = i then u.entry a j else 0 := by
  rw [entry, entry, Finset.sum_mul]
  have h (b : B) :
      u.q b * d.toCountableUnits.repeated (layout k b) a c *
        (∑ m, u.q m * d.toCountableUnits.repeated (layout k m) i j) =
      u.q b * (if c = i then d.toCountableUnits.repeated (layout k b) a j else 0) := by
    rw [Finset.mul_sum, Finset.sum_eq_single b]
    · rw [(d.toCountableUnits.repeated_commute _ (u.central b) a c).symm.mul_mul_mul_comm,
        (u.proj b).isIdempotentElem.eq, CountableUnits.repeated_mul]
    · intro m _ hm
      rw [(d.toCountableUnits.repeated_commute _ (u.central m) a c).symm.mul_mul_mul_comm,
        u.disjoint _ _ hm.symm, zero_mul]
    · simp
  simp only [h]
  by_cases ht : c = i <;> simp [ht, entry]

theorem entry_total (k : ℕ) [NeZero k] : ∑ a : B × Fin k, u.entry a a = 1 := by
  rw [show (fun a : B × Fin k => u.entry a a) =
      (fun a => ∑ b, u.q b * d.toCountableUnits.repeated (layout k b) a a) from rfl,
    Finset.sum_comm]
  simp only [← Finset.mul_sum, CountableUnits.repeated_sum, mul_one, u.total]

/-- On the old leading coordinates only the named atom contributes. -/
theorem entry_column (b : B) (i j t : Fin k) :
    u.entry (b,i) (b,j) * d.e t t = if j = t then u.q b * d.e i t else 0 := by
  rw [entry, Finset.sum_mul, Finset.sum_eq_single b]
  · rw [mul_assoc, ← layout_first b t, CountableUnits.repeated_column]
    simp only [Prod.mk.injEq, true_and, layout_first, mul_ite, mul_zero]
  · intro m _ hm
    rw [mul_assoc, ← layout_first m t, CountableUnits.repeated_column,
      ite_eq_right (fun he => hm (congrArg Prod.fst he.symm)), mul_zero]
  · simp

end UniqueCFT.Entropy.Planar.CountableMatrix.Atoms
end
