module

public import UniqueCFT.Entropy.Planar.Basis.Completion

/-! An increasing sequence of orthonormal columns. Each extension
captures a prescribed member of the orbit of the initial projection,
so only countably many extensions are required in a separable space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : Op H} {S : VonNeumannAlgebra H} {v : ℕ → Op H} {n : ℕ}

theorem Columns.append (h : Columns Q S (Finset.range n) v) (hm : Q ∈ S)
    (hq : IsStarProjection Q) (hc : AbelianCorner Q S) (hr : Reserve Q S)
    {y : Op H} (hy : y ∈ S) :
    ∃ w : ℕ → Op H, Columns Q S (Finset.range (n + 1)) w ∧
      (∀ i < n, w i = v i) ∧ block (Finset.range (n + 1)) w * (y * Q) = y * Q := by
  obtain ⟨u, hu, hs, he, hd, hfit⟩ := h.complete hm hq hc hr hy
  let w := Function.update v n u
  have hw : w n = u := Function.update_self _ _ _
  have hprev (i : ℕ) (hi : i ∈ Finset.range n) : w i = v i :=
    Function.update_of_ne (Finset.mem_range.mp hi).ne _ _
  refine ⟨w, ?_, fun i hi => hprev i (Finset.mem_range.mpr hi), ?_⟩
  · rw [Finset.range_add_one]
    constructor
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hw.symm ▸ hu
      rw [hprev i hi]
      exact h.mem i hi
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [hw, hs]
      rw [hprev i hi]
      exact h.support i hi
    · intro i hi j hj
      rcases Finset.mem_insert.mp hi with rfl | hi <;>
        rcases Finset.mem_insert.mp hj with rfl | hj
      · rw [hw, he, ite_eq_left rfl]
      · rw [hw, hprev j hj, ite_eq_right (Finset.mem_range.mp hj).ne']
        simpa only [star_star] using star_zero_of_mul (hd j hj)
      · rw [hw, hprev i hi, ite_eq_right (Finset.mem_range.mp hi).ne, hd i hi]
      · rw [hprev i hi, hprev j hj, h.pair i hi j hj]
  · have hb : block (Finset.range n) w = block (Finset.range n) v :=
      Finset.sum_congr rfl fun i hi => by rw [hprev i hi]
    rw [block, Finset.sum_range_succ, hw]
    exact (congrArg (fun x : Op H => (x + u * star u) * (y * Q)) hb).trans hfit

/-- The first column is the given projection. The next column
incorporates the prescribed reading on the remaining orthogonal part. -/
theorem columns_of_sequence (hm : Q ∈ S) (hq : IsStarProjection Q)
    (hc : AbelianCorner Q S) (hr : Reserve Q S) {y : ℕ → Op H} (hy : ∀ i, y i ∈ S) :
    ∃ v : ℕ → Op H, (∀ n, Columns Q S (Finset.range n) v) ∧ v 0 = Q ∧
      ∀ i, block (Finset.range (i + 2)) v * (y i * Q) = y i * Q := by
  let C := fun n : ℕ => {v : ℕ → Op H // Columns Q S (Finset.range (n + 1)) v}
  have hstart : Columns Q S (Finset.range 1) (fun _ => Q) := by
    refine ⟨fun _ _ => hm, fun _ _ => hq.isIdempotentElem.eq, ?_⟩
    intro i hi j hj
    simp only [Finset.mem_range] at hi hj
    rw [ite_eq_left (by omega : i = j), hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq]
  have hnext (n : ℕ) (a : C n) : ∃ b : C (n + 1),
      (∀ i < n + 1, b.val i = a.val i) ∧
      block (Finset.range (n + 2)) b.val * (y n * Q) = y n * Q := by
    obtain ⟨b, hb, he, hf⟩ := a.property.append hm hq hc hr (hy n)
    exact ⟨⟨b, hb⟩, he, hf⟩
  choose next hold hcover using hnext
  let a : ∀ n, C n := Nat.rec (motive := C) ⟨_, hstart⟩ next
  let v := fun i => (a i).val i
  have he (i n : ℕ) (hi : i ≤ n) : (a n).val i = v i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hold n (a n) i (Nat.lt_succ_of_le hn)).trans ih
  refine ⟨v, ?_, rfl, ?_⟩
  · intro n
    have hn (i : ℕ) (hi : i ∈ Finset.range n) : i ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self n))
    have hs (i : ℕ) (hi : i ∈ Finset.range n) := he i n (Finset.mem_range.mp hi).le
    constructor
    · intro i hi
      rw [← hs i hi]
      exact (a n).property.mem i (hn i hi)
    · intro i hi
      rw [← hs i hi]
      exact (a n).property.support i (hn i hi)
    · intro i hi j hj
      rw [← hs i hi, ← hs j hj]
      exact (a n).property.pair i (hn i hi) j (hn j hj)
  · intro i
    have hb : block (Finset.range (i + 2)) v = block (Finset.range (i + 2)) (a (i + 1)).val := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [he j (i + 1) (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
    rw [hb]
    exact hcover i (a i)

end UniqueCFT.Entropy.Planar.Basis
end
