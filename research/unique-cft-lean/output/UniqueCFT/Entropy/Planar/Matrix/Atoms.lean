module

public import UniqueCFT.Entropy.Planar.Matrix.Definition

/-! Joint spectral atoms for a finite prefix of commuting projections.
Zero atoms are allowed. Each old binary test has a definite value on
every atom of every subsequent refinement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.CountableMatrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} (d : CountableMatrix S)

/-- A finite orthogonal partition commuting with all the generators. -/
structure Atoms (B : Type) [Fintype B] where
  q : B → Op H
  mem : ∀ b, q b ∈ S
  proj : ∀ b, IsStarProjection (q b)
  disjoint : ∀ b c, b ≠ c → q b * q c = 0
  total : ∑ b, q b = 1
  commute : ∀ b k, Commute (q b) (d.p k)
  central : ∀ b i j, Commute (q b) (d.e i j)

namespace Atoms

variable {d} {B : Type} [Fintype B] (u : d.Atoms B)

/-- A binary test is resolved by the current partition. -/
def Reads (k : ℕ) : Prop :=
  ∃ f : B → Bool, ∀ b, d.p k * u.q b = if f b then u.q b else 0

def branch (p : Op H) (i : Bool) : Op H := if i then p else 1 - p

theorem branch_mem {p : Op H} (hp : p ∈ S) (i : Bool) :
    branch p i ∈ S := by
  cases i
  · exact sub_mem (one_mem _) hp
  · exact hp

theorem branch_proj {p : Op H} (hp : IsStarProjection p) (i : Bool) :
    IsStarProjection (branch p i) := by
  cases i
  · exact hp.one_sub
  · exact hp

omit [CompleteSpace H] in
theorem branch_commute {p a : Op H} (hp : Commute p a) (i : Bool) :
    Commute (branch p i) a := by
  cases i
  · exact (Commute.one_left a).sub_left hp
  · exact hp

theorem branch_disjoint {p : Op H} (hp : IsStarProjection p) {i j : Bool}
    (h : i ≠ j) : branch p i * branch p j = 0 := by
  cases i <;> cases j
  · contradiction
  · exact hp.one_sub_mul_self
  · exact hp.mul_one_sub_self
  · contradiction

/-- Refine all atoms simultaneously by the next commuting test. -/
def refineAt (k : ℕ) : d.Atoms (B × Bool) where
  q b := u.q b.1 * branch (d.p k) b.2
  mem b := mul_mem (u.mem _) (branch_mem (d.p_mem k) _)
  proj b := (u.proj _).mul (branch_proj (d.proj k) _)
    (branch_commute (u.commute _ k).symm _).symm
  disjoint := by
    rintro ⟨b,i⟩ ⟨c,j⟩ h
    dsimp only
    rw [(branch_commute (u.commute c k).symm i).mul_mul_mul_comm]
    by_cases he : b = c
    · subst c
      have hij : i ≠ j := fun ht => h (by rw [ht])
      rw [branch_disjoint (d.proj k) hij, mul_zero]
    · rw [u.disjoint _ _ he, zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, branch, ite_true, Bool.false_eq_true, ite_false,
      ← mul_add, add_sub_cancel, mul_one, u.total]
  commute b l := (u.commute _ _).mul_left (branch_commute (d.commute _ _) _)
  central b i j := (u.central _ _ _).mul_left (branch_commute (d.central _ _ _) _)

theorem reads_refine {l : ℕ} (h : u.Reads l) (k : ℕ) : (u.refineAt k).Reads l := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun b => f b.1, fun b => ?_⟩
  simp only [refineAt, ← mul_assoc, hf, ite_mul, zero_mul]

theorem reads_self (k : ℕ) : (u.refineAt k).Reads k := by
  refine ⟨Prod.snd, fun b => ?_⟩
  change d.p k * (u.q b.1 * branch (d.p k) b.2) = _
  rw [← mul_assoc, (u.commute _ k).symm.eq, mul_assoc]
  rcases b with ⟨i, _ | _⟩
  · change u.q i * (d.p k * (1 - d.p k)) = 0
    rw [(d.proj k).mul_one_sub_self, mul_zero]
  · change u.q i * (d.p k * d.p k) = u.q i * d.p k
    rw [(d.proj k).isIdempotentElem.eq]

end Atoms

def trivialAtoms : d.Atoms Unit where
  q _ := 1
  mem _ := one_mem _
  proj _ := .one _
  disjoint i j h := False.elim (h (Subsingleton.elim i j))
  total := by simp
  commute _ _ := Commute.one_left _
  central _ _ _ := Commute.one_left _

theorem exists_atoms (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (u : d.Atoms B), ∀ k < n, u.Reads k := by
  induction n with
  | zero => exact ⟨Unit, inferInstance, inferInstance, d.trivialAtoms, fun _ h => by omega⟩
  | succ n ih =>
    obtain ⟨B, hB, hB', u, hu⟩ := ih
    refine ⟨B × Bool, inferInstance, inferInstance, u.refineAt n, fun k hk => ?_⟩
    rcases (Nat.lt_succ_iff.mp hk).eq_or_lt with h | h
    · exact h.symm ▸ u.reads_self n
    · exact u.reads_refine (hu k h) n

end UniqueCFT.Entropy.Planar.CountableMatrix
end
