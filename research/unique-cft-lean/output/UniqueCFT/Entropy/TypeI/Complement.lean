module

public import UniqueCFT.Entropy.TypeI.Resolution

/-!
# Matrix units on the multiplicity space

Take rank-one operators in one corner and repeat them on all equal
diagonal blocks. Their sum resolves the identity because the vectors
in the chosen corner form a complete orthonormal basis.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open InnerProductSpace
namespace Units

variable {u : Units H ι} {o : ι}

theorem coefficient_star (u : Units H ι) (a : H →L[ℂ] H) (i j : ι) :
    star (u.coefficient a i j) = u.coefficient (star a) j i := by
  apply u.ext_left
  intro k
  have h := congrArg star (u.coefficient_unit a i j k k)
  simpa only [star_mul,u.adj,mul_assoc,u.unit_coefficient] using h

theorem by_columns {a b : H →L[ℂ] H} (o : ι)
    (h : ∀ k x, a (u.e k o x) = b (u.e k o x)) : a = b := by
  apply u.ext_right
  intro k
  rw [← u.mul k o k]
  exact ContinuousLinearMap.ext fun x => h k (u.e o k x)

namespace Corner

variable (b : Corner u o)

/-- Repeat a matrix unit from the chosen corner on all blocks. -/
def entry (i j : b.Index) : H →L[ℂ] H := u.coefficient (rankOne ℂ (b.vec i) (b.vec j)) o o

theorem invariant (i j : b.Index) : u.Invariant (b.entry i j) :=
  u.invariant _ _ _

theorem apply_entry (i j : b.Index) (k : ι) (x : H) :
    b.entry i j (u.e k o x) = inner ℂ (b.vec j) x • u.e k o (b.vec i) := by
  change (u.coefficient (rankOne ℂ (b.vec i) (b.vec j)) o o * u.e k o) x = _
  rw [u.coefficient_unit]
  have hi : inner ℂ (b.vec j) (u.e o o x) = inner ℂ (b.vec j) x := by
    have he : inner ℂ (b.vec j) (u.e o o x) =
        inner ℂ (star (u.e o o) (b.vec j)) x :=
      (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    rwa [u.adj,b.fixed] at he
  change u.e k o (rankOne ℂ (b.vec i) (b.vec j) (u.e o o x)) = _
  rw [rankOne_apply,hi,map_smul]

theorem adj (i j : b.Index) : star (b.entry i j) = b.entry j i := by
  rw [entry,entry,u.coefficient_star,ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne]

theorem mul (i j k : b.Index) : b.entry i j * b.entry j k = b.entry i k := by
  apply by_columns (u := u) o
  intro l x
  change b.entry i j (b.entry j k (u.e l o x)) = _
  rw [b.apply_entry,map_smul,b.apply_entry,b.apply_entry,
    inner_self_eq_norm_sq_to_K,b.ortho.1]
  simp

theorem zero (i j k l : b.Index) (h : j ≠ k) : b.entry i j * b.entry k l = 0 := by
  apply by_columns (u := u) o
  intro m x
  change b.entry i j (b.entry k l (u.e m o x)) = _
  rw [b.apply_entry,map_smul,b.apply_entry,b.ortho.2 h]
  simp

theorem entry_total (x : H) : HasSum (fun i => b.entry i i x) x := by
  refine resolution (fun i => b.entry i i) (fun i => b.adj i i)
    (fun i => b.mul i i i) (fun i j hij => b.zero i i j j hij) ?_ x
  intro y hy
  have hz (k : ι) : u.e o k y = 0 := by
    have ht := b.total (u.e o k y) (DFunLike.congr_fun (u.mul o o k) y)
    have h (j : b.Index) : inner ℂ (b.vec j) (u.e o k y) • b.vec j = 0 := by
      have he := b.apply_entry j j o (u.e o k y)
      rw [b.fixed,show u.e o o (u.e o k y) = u.e o k y from
        DFunLike.congr_fun (u.mul o o k) y] at he
      have hc : b.entry j j (u.e o k y) = u.e o k (b.entry j j y) :=
        DFunLike.congr_fun (b.invariant j j o k).eq y
      rw [← he,hc,hy,map_zero]
    exact ht.unique (by simp only [h]; exact hasSum_zero)
  have hk (k : ι) : u.e k k y = 0 := by
    rw [← u.mul k o k]
    change u.e k o (u.e o k y) = _
    rw [hz,map_zero]
  exact (u.total y).unique (by simp only [hk]; exact hasSum_zero)

def complement : Units H b.Index where
  e := b.entry
  mul := b.mul
  zero := b.zero
  adj := b.adj
  total := b.entry_total

end Corner
end Units
end UniqueCFT.Entropy.TypeI
end
