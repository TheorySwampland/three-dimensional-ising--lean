module

public import UniqueCFT.Entropy.Curve.RecordAtoms
public import UniqueCFT.Entropy.Planar.Diagonal.Approx
import UniqueCFT.Entropy.Planar.Partition.Generation

/-! Any classical record on a separable Hilbert space can be exhausted
by finite records in its own algebra. The approximations retain all
projections in each fixed prefix of a generating sequence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Planar Filter TopologicalSpace
open Planar.CountableMatrix.Atoms

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H}

namespace RecordAtoms

variable {B : Type} [Fintype B] (d : RecordAtoms S B) {p a : Op H}

def refine (h : Apart S S) (hp : p ∈ S) (hp' : IsStarProjection p) :
    RecordAtoms S (B × Bool) where
  q b := d.q b.1 * branch p b.2
  mem b := mul_mem (d.mem _) (branch_mem hp _)
  proj b := (d.proj _).mul (branch_proj hp' _)
    (VonNeumannAlgebra.mem_commutant_iff.mp (h (branch_mem hp _)) _ (d.mem _))
  disjoint := by
    rintro ⟨i,j⟩ ⟨k,l⟩ he
    dsimp only
    have hc : Commute (branch p j) (d.q k) :=
      VonNeumannAlgebra.mem_commutant_iff.mp (h (d.mem k)) _ (branch_mem hp j)
    rw [hc.mul_mul_mul_comm]
    by_cases hik : i = k
    · subst k
      have hjl : j ≠ l := fun ht => he (by rw [ht])
      rw [branch_disjoint hp' hjl,mul_zero]
    rw [d.disjoint _ _ hik,zero_mul]
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,branch,ite_true,Bool.false_eq_true,ite_false,
      ← mul_add,add_sub_cancel,mul_one,d.total]

theorem prior (h : Apart S S) (hp : p ∈ S) (hp' : IsStarProjection p) :
    d.net ≤ (d.refine h hp hp').net := by
  apply Planar.algebra_le (S := fun _ => Set.range d.q) (A := ∅) |>.mpr
  rintro _ ⟨i,rfl⟩
  have ht := add_mem ((d.refine h hp hp').net_mem (i,true))
    ((d.refine h hp hp').net_mem (i,false))
  change d.q i * p + d.q i * (1-p) ∈ _ at ht
  rwa [← mul_add,add_sub_cancel,mul_one] at ht

theorem latest (h : Apart S S) (hp : p ∈ S) (hp' : IsStarProjection p) :
    p ∈ (d.refine h hp hp').net := by
  have ht := sum_mem (t := Finset.univ) fun i _ => (d.refine h hp hp').net_mem (i,true)
  change (∑ i, d.q i * p) ∈ _ at ht
  rwa [← Finset.sum_mul,d.total,one_mul] at ht

def first (S : VonNeumannAlgebra H) : RecordAtoms S Unit where
  q _ := 1
  mem _ := one_mem _
  proj _ := .one _
  disjoint i j h := False.elim (h (Subsingleton.elim i j))
  total := by simp

theorem finite_stages (h : Apart S S) {p : ℕ → Op H} (hm : ∀ n, p n ∈ S)
    (hp : ∀ n, IsStarProjection (p n)) (n : ℕ) :
    ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (d : RecordAtoms S B), ∀ i < n, p i ∈ d.net := by
  induction n with
  | zero => exact ⟨Unit,inferInstance,inferInstance,first S,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    obtain ⟨B,hB,hB',d,hd⟩ := ih
    refine ⟨B × Bool,inferInstance,inferInstance,d.refine h (hm n) (hp n),fun i hi => ?_⟩
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with he|he
    · subst i
      exact d.latest h (hm n) (hp n)
    exact d.prior h (hm n) (hp n) (hd i he)

end RecordAtoms

theorem finite_record_approx [SeparableSpace H] (h : Apart S S) :
    ∃ E : ℕ → VonNeumannAlgebra H, (∀ n, FiniteRecord (E n)) ∧ (∀ n, E n ≤ S) ∧
      S ≤ limitHull E := by
  obtain ⟨p,hm,hp,hc⟩ := Planar.Partition.exists_generators S
  have hex (n : ℕ) : ∃ V : VonNeumannAlgebra H, FiniteRecord V ∧ V ≤ S ∧ ∀ i < n, p i ∈ V := by
    obtain ⟨B,hB,hB',d,hd⟩ := RecordAtoms.finite_stages h hm hp n
    exact ⟨d.net,d.finite,d.net_le,hd⟩
  choose E he hs hr using hex
  refine ⟨E,he,hs,?_⟩
  intro a ha
  apply mem_limitHull.mpr
  intro b hb
  have hb' : b ∈ S.commutant := hc b fun n =>
    hb _ (Approx.of_eventual ((eventually_gt_atTop n).mono fun m hmn => hr m n hmn))
  exact (VonNeumannAlgebra.mem_commutant_iff.mp hb' _ ha).symm

end UniqueCFT.Entropy.PulseWord.Algebra
end
