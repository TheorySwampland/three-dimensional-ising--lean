module

public import UniqueCFT.Lattice.Transfer.Box
public import UniqueCFT.Lattice.ExternalField.Separated

/-! Uniform odds for two separated finite records of the infinite critical state. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter Entropy Entropy.Transfer Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius eventually_subset_box)
open scoped Classical

variable {n : ℕ} {A B : Finset Site}

/-- Express a bulk observation using vertices of an enclosing box. -/
def block (n : ℕ) (A : Finset Site) : Finset ↥(box n) :=
  Finset.univ.filter fun x => x.val ∈ A

@[simp] theorem mem_block {i : ↥(box n)} : i ∈ block n A ↔ i.val ∈ A := by
  simp [block]

def blockPattern (n : ℕ) (a : Pattern A) : Pattern (block n A) :=
  fun i => a ⟨i.val.val, mem_block.mp i.property⟩

lemma blockPattern_iff (ha : A ⊆ box n) (σ : BoxConfig n) (a : Pattern A) :
    (fun i : ↥(block n A) => σ i.val) = blockPattern n a ↔ bulkRead σ ∈ cylinder a := by
  change _ ↔ readPattern A (bulkRead σ) = a
  constructor
  · intro he
    funext i
    rw [readPattern, bulkRead_of_mem σ (ha i.property)]
    exact congrFun he ⟨⟨i.val, ha i.property⟩, mem_block.mpr i.property⟩
  · intro he
    funext i
    have h : bulkRead σ i.val.val = blockPattern n a i :=
      congrFun he ⟨i.val.val, mem_block.mp i.property⟩
    rwa [bulkRead_of_mem σ i.val.property] at h

private theorem univ_eq {X : Type*} (d d' : Fintype X) :
    @Finset.univ X d = @Finset.univ X d' := by rw [Subsingleton.elim d d']

theorem eventProb_pair (ha : A ⊆ box n) (hb : B ⊆ box n) (a : Pattern A) (b : Pattern B) :
    eventProb n (cylinder a ∩ cylinder b) =
      blockWeight (boxCoupling n) 0 (block n A) (block n B) (blockPattern n a)
        (blockPattern n b) / freeBoxPartition n := by
  rw [eventProb, eventWeight, Record.weightSum, blockWeight]
  apply congrArg (fun v : ℝ => v / freeBoxPartition n)
  refine Finset.sum_congr (univ_eq _ _) ?_
  intro σ _
  simp only [Set.mem_preimage, Set.mem_inter_iff, blockPattern_iff ha, blockPattern_iff hb]

lemma eventProb_odds (ha : A ⊆ box n) (hb : B ⊆ box n) {C : ℝ}
    (ht : CrossRatioBound (blockWeight (boxCoupling n) 0 (block n A) (block n B)) C) :
    CrossRatioBound
      (fun (a : Pattern A) (b : Pattern B) => eventProb n (cylinder a ∩ cylinder b)) C := by
  intro a a' b b'
  simp only [eventProb_pair ha hb]
  rw [div_mul_div_comm, div_mul_div_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (ht (blockPattern n a) (blockPattern n a') (blockPattern n b) (blockPattern n b'))
    (mul_self_nonneg _)

/-- At any fixed aspect ratio one constant suffices for all finite records,
including those outside every prescribed box. -/
theorem exists_pair_odds (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ A B : Finset Site,
      (∀ i ∈ A, latticeRadius (i - o) ≤ k * R) →
      (∀ i ∈ A, ∀ j ∈ B, R ≤ latticeRadius (j - i)) →
      CrossRatioBound (pair ν.val A B) C := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_separated_crossRatio ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR A B hs ht
  apply CrossRatioBound.of_tendsto (fun a b => tendsto_pair ν a b)
  filter_upwards [eventually_subset_box A, eventually_subset_box B] with n ha hb'
  refine eventProb_odds (n := n) ha hb' ?_
  exact h (box n) o R hR _ _ (fun i hi => hs _ (mem_block.mp hi))
    (fun i hi j hj => ht _ (mem_block.mp hi) _ (mem_block.mp hj)) 0

end UniqueCFT.Transfer
end
