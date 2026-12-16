module

public import UniqueCFT.Lattice.Mixing.Bond

/-!
# Suppressing edges in the current and random-cluster expansions

For a current, forcing an edge to be vacant has the same weight as setting
its coupling to zero. In the random-cluster expansion one must additionally
pay the closed-edge factor. Independent Bernoulli noise supplies that factor.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [DecidableEq E] (g : Graph V E)

/-- Zero out the couplings off an edge set, retaining the labels and endpoints. -/
def currentMask (A : Finset E) : Graph V E where
  left := g.left
  right := g.right
  coupling e := if e ∈ A then g.coupling e else 0
  nonneg e := by split <;> [exact g.nonneg e; exact le_rfl]

/-- Independently open each edge of S with probability one minus exp(-J).
The variable B ranges over subsets of S. -/
def currentNoise (S B : Finset E) : ℝ :=
  (∏ e ∈ B, (1 - Real.exp (-g.coupling e))) *
    ∏ e ∈ S \ B, Real.exp (-g.coupling e)

theorem currentNoise_nonneg (S B : Finset E) : 0 ≤ currentNoise g S B :=
  mul_nonneg (Finset.prod_nonneg fun e _ =>
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (g.nonneg e))))
    (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)

theorem currentNoise_sum (S : Finset E) :
    ∑ B ∈ S.powerset, currentNoise g S B = 1 := by
  unfold currentNoise
  rw [← Finset.prod_add]
  simp

/-- Forcing all the noise edges into A leaves just the cost of closing S ∖ A. -/
theorem currentNoise_sum_subsets {S A : Finset E} (hA : A ⊆ S) :
    (∑ B ∈ A.powerset, currentNoise g S B) =
      ∏ e ∈ S \ A, Real.exp (-g.coupling e) := by
  calc
    _ = (∑ B ∈ A.powerset, currentNoise g A B) *
        ∏ e ∈ S \ A, Real.exp (-g.coupling e) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun B hB => ?_
      have hBA := Finset.mem_powerset.mp hB
      have he : S \ B = (A \ B) ∪ (S \ A) := by
        ext e
        simp only [Finset.mem_sdiff, Finset.mem_union]
        by_cases ha : e ∈ A
        · simp [ha, hA ha]
        · simp [ha, mt (@hBA e) ha]
      unfold currentNoise
      rw [he, Finset.prod_union (Finset.disjoint_sdiff.mono_left Finset.sdiff_subset),
        mul_assoc]
    _ = _ := by rw [currentNoise_sum, one_mul]

variable [Fintype V] [DecidableEq V] [Fintype E]

/-- The vacant-edge identity also holds with arbitrary prescribed sources. -/
theorem currentMask_mass (D : Finset V) (p : Source V) (n : State E) (A : Finset E) :
    (currentMask g A).mass D p n =
      if occupied n ⊆ A then g.mass D p n else 0 := by
  have hw :
      (∏ e, edgeWeight ((currentMask g A).coupling e) (n e)) =
      if occupied n ⊆ A then ∏ e, edgeWeight (g.coupling e) (n e) else 0 := by
    split
    next h =>
      refine Finset.prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ A
      · simp [currentMask, he]
      · have hn : n e = 0 := by simpa using mt (@h e) he
        simp [currentMask, hn, edgeWeight]
    next h =>
      obtain ⟨e, he, ha⟩ := Finset.not_subset.mp h
      have hn := mem_occupied.mp he
      apply Finset.prod_eq_zero (Finset.mem_univ e)
      simp only [currentMask, ha, ↓reduceIte]
      generalize n e = i at hn ⊢
      fin_cases i <;> simp_all [edgeWeight]
  have hs : (currentMask g A).source n = g.source n := rfl
  have hd : (currentMask g A).edges D = g.edges D := rfl
  by_cases h : occupied n ⊆ A <;> simp [Graph.mass, Graph.weight, hs, hd, hw, h]

/-- Restrict the random-cluster edge set and pay for the closed edges. -/
theorem currentMask_fkMass {D : Finset V} {B : Finset E} (hB : B ⊆ g.edges D)
    (A : Finset E) :
    fkMass (currentMask g A) D B * (∏ e ∈ g.edges D \ A, Real.exp (-g.coupling e)) =
      if B ⊆ A then fkMass g D B else 0 := by
  have hc : (∏ e ∈ g.edges D \ A, Real.exp (-g.coupling e)) =
      ∏ e ∈ g.edges D, if e ∈ A then 1 else Real.exp (-g.coupling e) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.filter_notMem_eq_sdiff]
  have hd : (currentMask g A).edges D = g.edges D := rfl
  unfold fkMass fkBond
  rw [mul_right_comm, hd, hc, ← Finset.prod_mul_distrib]
  split
  next h =>
    refine congrArg (· * _) (Finset.prod_congr rfl fun e _ => ?_)
    by_cases ha : e ∈ A
    · simp [currentMask, ha]
    · simp [currentMask, ha, mt (@h e) ha]
  next h =>
    obtain ⟨e, he, ha⟩ := Finset.not_subset.mp h
    apply mul_eq_zero_of_left
    apply Finset.prod_eq_zero (hB he)
    simp [currentMask, ha, he]

end UniqueCFT.Mixing

end
