module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith

/-! A decreasing envelope for rates on a finite set of gaps.
The envelope is constant above the longest gap. Repeated lengths
and zero displacements do not require a special choice of ordering. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Set

theorem rate_envelope {ι : Type*} (A : Set ι) (d k : ι → ℝ) {C ε : ℝ}
    (hC : 1 ≤ C) (hε : 0 ≤ ε) (hk : ∀ i ∈ A, k i ∈ Icc (1:ℝ) C)
    (ho : ∀ i ∈ A, ∀ j ∈ A, 0 < d i → d i ≤ d j → k j ≤ k i+ε) :
    ∃ (l : ℝ → ℝ) (b : ℝ), Antitone l ∧ b ∈ Icc (1:ℝ) C ∧
      (∀ t, l t ∈ Icc b C) ∧ (∀ t, (∀ i ∈ A, d i ≤ t) → l t = b) ∧
      ∀ i ∈ A, 0 < d i → |k i-l (d i)| ≤ ε := by
  let S := fun t => insert C {r | ∃ i ∈ A, 0 < d i ∧ d i ≤ t ∧ k i = r}
  let B := insert C {r | ∃ i ∈ A, 0 < d i ∧ k i = r}
  have hb : B.Nonempty := ⟨C,mem_insert _ _⟩
  have hs (t) : (S t).Nonempty := ⟨C,mem_insert _ _⟩
  have hB : ∀ r ∈ B, 1 ≤ r := by
    rintro r (rfl|⟨i,hi,_,rfl⟩)
    · exact hC
    exact (hk i hi).1
  have hsub (t) : S t ⊆ B := by
    rintro r (rfl|⟨i,hi,hd,_,rfl⟩)
    · exact mem_insert _ _
    exact Or.inr ⟨i,hi,hd,rfl⟩
  have hbb : BddBelow B := ⟨1,hB⟩
  have hbs (t) : BddBelow (S t) := hbb.mono (hsub t)
  refine ⟨fun t => sInf (S t),sInf B,?_,⟨le_csInf hb hB,csInf_le hbb (mem_insert _ _)⟩,
    fun t => ⟨le_csInf (hs t) (fun r hr => csInf_le hbb (hsub t hr)),
      csInf_le (hbs t) (mem_insert _ _)⟩,?_,?_⟩
  · intro s t hst
    apply le_csInf (hs s)
    rintro r (rfl|⟨i,hi,hp,hd,rfl⟩)
    · exact csInf_le (hbs t) (mem_insert _ _)
    exact csInf_le (hbs t) (Or.inr ⟨i,hi,hp,hd.trans hst,rfl⟩)
  · intro t ht
    suffices S t = B from congrArg sInf this
    refine Subset.antisymm (hsub t) ?_
    rintro r (rfl|⟨i,hi,hp,rfl⟩)
    · exact mem_insert _ _
    exact Or.inr ⟨i,hi,hp,ht i hi,rfl⟩
  intro i hi hd
  have hl : sInf (S (d i)) ≤ k i := csInf_le (hbs _) (Or.inr ⟨i,hi,hd,le_rfl,rfl⟩)
  rw [abs_of_nonneg (sub_nonneg.mpr hl),sub_le_comm]
  apply le_csInf (hs _)
  rintro r (rfl|⟨j,hj,hp,hdj,rfl⟩)
  · exact (sub_le_self _ hε).trans (hk _ hi).2
  linarith only [ho j hj i hi hp hdj]

end UniqueCFT.Rigidity.Velocity.Circuit
end
