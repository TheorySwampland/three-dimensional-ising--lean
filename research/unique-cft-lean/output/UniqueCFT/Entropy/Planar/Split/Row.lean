module

public import UniqueCFT.Entropy.Planar.Split.Factor
public import UniqueCFT.Entropy.Planar.CompressionPair

/-! A small window and the matrix units of a surrounding annulus.
The product of the two update projections still reads the intervening
ring. A smaller projection with scalar compressions on that ring will
generate an intermediate type I factor. The row identities keep track
of all words in these generators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open PulseWord.Algebra Set
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {X : Operators H} {a : Op H}

/-- The doubled-space invariant-subspace argument for a family closed
under adjoints. Off-diagonal matrix units need not be self-adjoint. -/
theorem preserve_relation_star (hs : ∀ x ∈ X, star x ∈ X)
    {K : Submodule ℂ (Double.Space H)} (hK : IsClosed (K : Set (Double.Space H)))
    (h : ∀ x ∈ X, ∀ v ∈ K, Double.diag x v ∈ K) (ha : a ∈ (dual X).commutant) :
    ∀ v ∈ K, Double.diag a v ∈ K := by
  have : CompleteSpace K := hK.completeSpace_coe
  have hcc : a ∈ X.centralizer.centralizer := by
    intro b hb
    apply VonNeumannAlgebra.mem_commutant_iff.mp ha
    apply mem_dual.mpr
    rintro x (hx | hx)
    · exact hb x hx
    · exact hb x (by simpa only [star_star] using hs _ (mem_star.mp hx))
  have hc : K.starProjection * Double.diag a = Double.diag a * K.starProjection := by
    apply Double.lift_commutation hcc
    intro x hx
    apply ContinuousLinearMap.ext
    intro u
    apply Submodule.eq_starProjection_of_mem_orthogonal
      (h x hx _ (K.starProjection_apply_mem u))
    change Double.diag x u - Double.diag x (K.starProjection u) ∈ Kᗮ
    rw [← map_sub]
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v hv
    rw [← Double.adjoint_pair]
    exact (Submodule.mem_orthogonal K _).mp (Submodule.sub_starProjection_mem_orthogonal u)
      _ (h (star x) (hs x hx) v hv)
  intro v hv
  apply (Submodule.starProjection_eq_self_iff (K := K)).mp
  rw [← mul_apply_eq_comp, hc, mul_apply_eq_comp, Submodule.starProjection_eq_self_iff.mpr hv]

variable {S : VonNeumannAlgebra H} {R : Operators H} {P Q : Op H} {u : CountableUnits S}

/-- A commuting family of annular units, an inner update P with real
readings R, and a projection Q under their common first diagonal. -/
structure SplitRows (R : Operators H) (P Q : Op H) (u : CountableUnits S) : Prop where
  p : IsStarProjection P
  q : IsStarProjection Q
  sub : P * Q = Q
  sub' : u.e 0 0 * Q = Q
  one : 1 ∈ R
  adj : ∀ x ∈ R, IsSelfAdjoint x
  mul : ∀ x ∈ R, ∀ y ∈ R, ∃ z ∈ R, x * y = z
  central : ∀ i j, Commute (u.e i j) P
  separate : ∀ i j, ∀ a ∈ R, Commute (u.e i j) a
  compress : ∀ a ∈ R, ∃ b ∈ R, Commute b P ∧ P * a * P = b * P
  scalar : ∀ B : Op H, Commute B Q → ∀ a ∈ R, Commute B (Q * a * Q)

namespace SplitRows

def family (R : Operators H) (P Q : Op H) (u : CountableUnits S) : Operators H :=
  insert Q (insert P (R ∪ {x | ∃ i j, x = u.e i j}))

def factor (R : Operators H) (P Q : Op H) (u : CountableUnits S) : VonNeumannAlgebra H :=
  (dual (family R P Q u)).commutant

def row (Q : Op H) (u : CountableUnits S) (a : Op H) (k : ℕ) : Op H :=
  Q * a * u.e 0 k

variable (h : SplitRows R P Q u)
include h

theorem star_family : ∀ x ∈ family R P Q u, star x ∈ family R P Q u := by
  rintro x (rfl | rfl | hx | ⟨i,j,rfl⟩)
  · exact Or.inl h.q.isSelfAdjoint.star_eq
  · exact Or.inr (Or.inl h.p.isSelfAdjoint.star_eq)
  · exact Or.inr (Or.inr (Or.inl ((h.adj x hx).star_eq.symm ▸ hx)))
  · exact Or.inr (Or.inr (Or.inr ⟨j,i,u.star_unit _ _⟩))

theorem left : Q * P = Q := by
  simpa only [star_mul,h.p.isSelfAdjoint.star_eq,h.q.isSelfAdjoint.star_eq] using
    congrArg star h.sub

theorem left' : Q * u.e 0 0 = Q := by
  simpa only [star_mul,u.star_unit,h.q.isSelfAdjoint.star_eq] using congrArg star h.sub'

theorem row_one : row Q u 1 0 = Q := by rw [row, mul_one, h.left']

theorem row_projection {a : Op H} (ha : a ∈ R) (k : ℕ) :
    ∃ b ∈ R, row Q u a k * P = row Q u b k := by
  obtain ⟨b,hb,hc,he⟩ := h.compress a ha
  refine ⟨b,hb, ?_⟩
  have he' : Q * a * P = Q * b := by
    calc
      _ = Q * (P * a * P) := by simp only [← mul_assoc,h.left]
      _ = _ := by rw [he, hc.eq, ← mul_assoc, h.left]
  rw [row, mul_assoc, (h.central 0 k).eq, ← mul_assoc, he', row]

omit h in
theorem row_unit {a : Op H} (k i j : ℕ) :
    row Q u a k * u.e i j = if k = i then row Q u a j else 0 := by
  simp only [row, mul_assoc, u.mul_unit, mul_ite, mul_zero]

theorem row_generator {a : Op H} (ha : a ∈ R) (k : ℕ)
    {T : Op H} (hT : T ∈ family R P Q u) (hT' : T ≠ Q) :
    row Q u a k * T = 0 ∨ ∃ b ∈ R, ∃ l, row Q u a k * T = row Q u b l := by
  rcases hT with rfl | rfl | ht | ⟨i,j,rfl⟩
  · exact (hT' rfl).elim
  · obtain ⟨b,hb,he⟩ := h.row_projection ha k
    exact Or.inr ⟨b,hb,k,he⟩
  · obtain ⟨b,hb,he⟩ := h.mul a ha T ht
    exact Or.inr ⟨b,hb,k,by
      rw [row, mul_assoc, (h.separate 0 k T ht).eq, ← mul_assoc,
        mul_assoc Q a T, he, row]⟩
  · rw [row_unit]
    split
    · exact Or.inr ⟨a,ha,j,rfl⟩
    · exact Or.inl rfl

theorem row_corner {a : Op H} (ha : a ∈ R) (k : ℕ) {B : Op H} (hb : Commute B Q) :
    Commute B (row Q u a k * Q) := by
  have he : u.e 0 k * Q = if k = 0 then Q else 0 := by
    calc
      _ = (u.e 0 k * u.e 0 0) * Q := by rw [mul_assoc, h.sub']
      _ = _ := by rw [u.mul_unit]; split <;> simp [h.sub']
  rw [row, mul_assoc, he]
  split
  · exact h.scalar B hb a ha
  · rw [mul_zero]
    exact Commute.zero_right _

end SplitRows
end UniqueCFT.Entropy.Planar
end
