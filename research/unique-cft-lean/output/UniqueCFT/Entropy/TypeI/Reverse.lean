module

public import UniqueCFT.Entropy.TypeI.Complement
public import UniqueCFT.Entropy.TypeI.Split

/-!
# A split presented on its acting side

The type I intermediate algebra can be specified by a complete system
of matrix units acting on the inner side. The units on the complementary
multiplicity space have precisely the required commutant.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Units.Corner

variable {u : Units H ι} {o : ι} (b : Corner u o) {a : H →L[ℂ] H}

theorem apply_vec (i j : b.Index) : b.entry i j (b.vec j) = b.vec i := by
  have he := b.apply_entry i j o (b.vec j)
  simpa [b.fixed,inner_self_eq_norm_sq_to_K,b.ortho.1] using he

theorem scalar (ha : u.Invariant a) (hb : b.complement.Invariant a) (j : b.Index) :
    ∃ c : ℂ, a = c • (1 : H →L[ℂ] H) := by
  have hu : u.e o o (a (b.vec j)) = a (b.vec j) := by
    have h := DFunLike.congr_fun (ha o o).symm.eq (b.vec j)
    change u.e o o (a (b.vec j)) = a (u.e o o (b.vec j)) at h
    rwa [b.fixed] at h
  have hv (i : b.Index) : b.entry i j (a (b.vec j)) = a (b.vec i) := by
    have h := DFunLike.congr_fun (hb i j).symm.eq (b.vec j)
    change b.entry i j (a (b.vec j)) = a (b.entry i j (b.vec j)) at h
    rwa [b.apply_vec] at h
  let c := inner ℂ (b.vec j) (a (b.vec j))
  have he (i : b.Index) : a (b.vec i) = c • b.vec i := by
    have h := b.apply_entry i j o (a (b.vec j))
    rwa [hu,b.fixed,hv] at h
  have hw (i : b.Index) (k : ι) : a (u.e k o (b.vec i)) = c • u.e k o (b.vec i) := by
    have h := DFunLike.congr_fun (ha k o).eq (b.vec i)
    change a (u.e k o (b.vec i)) = u.e k o (a (b.vec i)) at h
    rwa [he,map_smul] at h
  refine ⟨c, b.complement.ext_right fun i => ?_⟩
  apply by_columns (u := u) o
  intro k x
  change a (b.entry i i (u.e k o x)) = c • b.entry i i (u.e k o x)
  rw [b.apply_entry,map_smul,hw,smul_comm]

theorem commute (ha : u.Invariant a) (hb : b.complement.Invariant a) (x : H →L[ℂ] H) :
    Commute a x := by
  apply b.complement.ext_right
  intro i
  obtain ⟨c,rfl⟩ := b.scalar ha hb i
  simp

theorem reverse {Q : VonNeumannAlgebra H} (hu : ∀ i j, u.e i j ∈ Q)
    (ha : b.complement.Invariant a) : a ∈ Q := by
  rw [← Q.commutant_commutant]
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro x hx
  have hi : u.Invariant x := fun i j =>
    (VonNeumannAlgebra.mem_commutant_iff.mp hx _ (hu i j)).symm
  apply u.commute_of_coefficient hi
  intro i j
  have hh : b.complement.Invariant (u.coefficient a i j) :=
    fun k l => (u.commute_coefficient (b.invariant k l) (ha k l).symm i j).symm
  exact (b.commute (u.invariant _ _ _) hh x).symm

end Units.Corner

variable {P Q : VonNeumannAlgebra H}

/-- Input in the opposite orientation. The indexing type of the
commuting matrix system is small by separability. -/
theorem split_of_inner [TopologicalSpace.SeparableSpace H] [Nonempty ι] (u : Units H ι)
    (hu : ∀ i j, u.e i j ∈ Q) (hz : ∀ z, u.Invariant z → z ∈ P.commutant) :
    Nonempty (Split P Q) := by
  obtain ⟨o⟩ := ‹Nonempty ι›
  obtain ⟨b⟩ := u.corner o
  exact ⟨⟨b.Index,b.complement,
    fun _ hx i j => VonNeumannAlgebra.mem_commutant_iff.mp (hz _ (b.invariant i j)) _ hx,
    fun _ h => b.reverse hu h⟩⟩

end UniqueCFT.Entropy.TypeI
end
