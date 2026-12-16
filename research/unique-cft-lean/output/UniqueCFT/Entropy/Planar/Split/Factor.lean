module

public import UniqueCFT.Entropy.Planar.Basis.Units
public import UniqueCFT.Entropy.Planar.Partition.Corner
public import UniqueCFT.Entropy.TypeI.Coefficient

/-! A full minimal projection with arbitrarily many disjoint
copies produces a type I factor. The commutant formulation of
minimality avoids choosing a scalar for each corner entry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter TopologicalSpace
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H} {Q : Op H}

namespace CountableUnits

variable (d : CountableUnits S)

private theorem partial_diag_le {s t : Finset ℕ} (h : s ⊆ t) :
    (∑ i ∈ t, d.e i i) * (∑ i ∈ s, d.e i i) = ∑ i ∈ s, d.e i i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_mul, Finset.sum_eq_single_of_mem j (h hj), d.mul_unit, ite_eq_left rfl]
  intro i _ hij
  rw [d.mul_unit, ite_eq_right hij]

theorem total_net (x : H) : HasSum (fun i => d.e i i x) x := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (d.total x) ε hε).exists
  filter_upwards [eventually_ge_atTop (Finset.range n)] with t ht
  let A := ∑ i ∈ t, d.e i i
  let B := ∑ i ∈ Finset.range n, d.e i i
  have ha : IsStarProjection A :=
    ⟨d.partial_diag_le (s := t) le_rfl, by simp [IsSelfAdjoint, A, d.star_unit]⟩
  have he : (1 - A) * (1 - B) = 1 - A := by
    have he' : A * B = B := d.partial_diag_le ht
    rw [mul_sub, mul_one, sub_mul, one_mul, he', sub_self, sub_zero]
  have hb := (1 - A).le_of_opNorm_le ha.one_sub.norm_le ((1 - B) x)
  rw [one_mul, ← mul_apply_eq_comp, he] at hb
  change dist (∑ i ∈ t, d.e i i x) x < ε
  rw [← sum_apply, dist_comm, dist_eq_norm]
  rw [dist_comm, dist_eq_norm] at hn
  exact lt_of_le_of_lt hb hn

def toUnits : TypeI.Units H ℕ where
  e := d.e
  mul i j k := (d.mul_unit i j j k).trans (ite_eq_left rfl)
  zero i j k l h := (d.mul_unit i j k l).trans (ite_eq_right h)
  adj := d.star_unit
  total := d.total_net

end CountableUnits

/-- Every operator commuting with the projection commutes with the
entire compression. This is the scalar corner property. -/
def MinimalCorner (Q : Op H) (S : VonNeumannAlgebra H) : Prop :=
  ∀ B : Op H, Commute B Q → ∀ a ∈ S, Commute B (Q * a * Q)

theorem MinimalCorner.abelian (h : MinimalCorner Q S) (hp : IsStarProjection Q) :
    AbelianCorner Q S := by
  intro x _ y hy
  apply h _ _ y hy
  change Q * x * Q * Q = Q * (Q * x * Q)
  rw [mul_assoc (Q * x), hp.isIdempotentElem.eq, ← mul_assoc Q (Q * x), ← mul_assoc,
    hp.isIdempotentElem.eq]

theorem MinimalCorner.generated (d : CountableUnits S)
    (h : MinimalCorner (d.e 0 0) S) (x : Op H) (hx : d.toUnits.Invariant x) :
    x ∈ S.commutant := by
  have hc (i j : ℕ) : Commute (d.e i j) x := (hx i j).symm
  apply VonNeumannAlgebra.mem_commutant_iff.mpr
  intro a ha
  apply d.entry_ext
  intro i j
  have ht := h _ (hc 0 0).symm (d.e 0 i * a * d.e j 0)
    (mul_mem (mul_mem (d.mem _ _) ha) (d.mem _ _))
  rw [d.corner_entry] at ht
  rw [← mul_assoc, mul_assoc (d.e 0 i * a), (hc j 0).symm.eq, ← mul_assoc,
    ← mul_assoc (d.e 0 i) x, (hc 0 i).eq]
  simpa only [mul_assoc] using ht.symm.eq

theorem MinimalCorner.units [SeparableSpace H] (h : MinimalCorner Q S)
    (hq : Q ∈ S) (hp : IsStarProjection Q) (ht : FullCorner Q S) (hr : Reserve Q S) :
    ∃ d : TypeI.Units H ℕ, (∀ i j, d.e i j ∈ S) ∧
      ∀ z, d.Invariant z → z ∈ S.commutant := by
  obtain ⟨d,hd⟩ := exists_countableUnits hq hp (h.abelian hp) ht hr
  exact ⟨d.toUnits,d.mem,MinimalCorner.generated d (hd.symm ▸ h)⟩

end UniqueCFT.Entropy.Planar
end
