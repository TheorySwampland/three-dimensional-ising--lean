module

public import UniqueCFT.Lattice.Transfer.Box

/-!
# Exact separation of spin records in the critical free state

Each finite-volume identity follows from exchanging replicas on the inside
of a cut with a fixed separating pattern. Taking the box limit preserves the
product identity without dividing by the probability of the pattern.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open Filter Entropy Entropy.Transfer QFTModel.Ising3D Record
open scoped Classical Topology

/-- The chosen finite set hits every interacting edge across the cut. -/
def Boundary (U : Set Site) (H : Finset Site) : Prop :=
  ∀ (n : ℕ) (i : ↥(box n)), i.val ∈ U → ∀ j : ↥(box n), j.val ∉ U →
    i.val ∈ H ∨ j.val ∈ H ∨ (boxCoupling n i j = 0 ∧ boxCoupling n j i = 0)

variable {U : Set Site} {A H B : Finset Site} {n : ℕ}

private def inside (U : Set Site) (n : ℕ) : Set ↥(box n) := {i | i.val ∈ U}

private theorem read_splice (σ τ : BoxConfig n) (U : Set Site) (i : Site) :
    bulkRead (splice (inside U n) σ τ) i = if i ∈ U then bulkRead τ i else bulkRead σ i := by
  by_cases hi : i ∈ box n <;> by_cases hu : i ∈ U <;> simp [bulkRead, hi, splice, inside, hu]

private theorem read_splice_in (hu : ∀ i ∈ A, i ∈ U) (a : Pattern A)
    (σ τ : BoxConfig n) (h : bulkRead τ ∈ cylinder a) :
    bulkRead (splice (inside U n) σ τ) ∈ cylinder a := by
  change readPattern A (bulkRead τ) = a at h
  change readPattern A _ = a
  rw [← h]
  funext i
  exact (read_splice σ τ U i.val).trans (ite_eq_left (hu i.val i.property))

private theorem read_splice_out (hu : ∀ i ∈ B, i ∉ U) (b : Pattern B)
    (σ τ : BoxConfig n) (h : bulkRead σ ∈ cylinder b) :
    bulkRead (splice (inside U n) σ τ) ∈ cylinder b := by
  change readPattern B (bulkRead σ) = b at h
  change readPattern B _ = b
  rw [← h]
  funext i
  exact (read_splice σ τ U i.val).trans (ite_eq_right (hu i.val i.property))

private theorem read_splice_boundary (U : Set Site) (h : Pattern H)
    (σ τ : BoxConfig n) (hσ : bulkRead σ ∈ cylinder h) (hτ : bulkRead τ ∈ cylinder h) :
    bulkRead (splice (inside U n) σ τ) ∈ cylinder h := by
  change readPattern H (bulkRead σ) = h at hσ
  change readPattern H (bulkRead τ) = h at hτ
  change readPattern H _ = h
  funext i
  rw [readPattern, read_splice]
  split
  · exact congrFun hτ i
  · exact congrFun hσ i

private theorem cut_of_agree (hb : Boundary U H) (h : Pattern H)
    (σ τ : BoxConfig n) (hσ : bulkRead σ ∈ cylinder h) (hτ : bulkRead τ ∈ cylinder h) :
    Cut (boxCoupling n) (inside U n) σ τ := by
  change readPattern H (bulkRead σ) = h at hσ
  change readPattern H (bulkRead τ) = h at hτ
  have he (i : ↥(box n)) (hi : i.val ∈ H) : σ i = τ i := by
    have hh : bulkRead σ i.val = bulkRead τ i.val := congrFun (hσ.trans hτ.symm) ⟨i, hi⟩
    simpa only [bulkRead_of_mem _ i.property] using hh
  intro i hi j hj
  exact (hb n i hi j hj).imp (he i) (Or.imp (he j) id)

private theorem eventWeight_classical (n : ℕ) (E : Set SpinConfiguration) :
    eventWeight n E =
      letI : DecidableEq ↥(box n) := fun x y => Classical.propDecidable (x = y)
      weightSum (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mass (boxCoupling n) 0)
        (bulkRead ⁻¹' E) := by
  exact congrArg (fun i => @weightSum (BoxConfig n) i
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mass (boxCoupling n) 0) (bulkRead ⁻¹' E))
    (Subsingleton.elim _ _)

theorem Boundary.exchange (hb : Boundary U H)
    (ha : ∀ i ∈ A, i ∈ U) (hc : ∀ i ∈ B, i ∉ U)
    (n : ℕ) (a : Pattern A) (h : Pattern H) (b : Pattern B) :
    eventProb n ((cylinder a ∩ cylinder b) ∩ cylinder h) * eventProb n (cylinder h) =
      eventProb n (cylinder a ∩ cylinder h) * eventProb n (cylinder h ∩ cylinder b) := by
  rw [mul_comm (eventProb n (cylinder a ∩ cylinder h))]
  simp only [eventProb, eventWeight_classical, div_mul_div_comm]
  refine congrArg (fun z => z / (freeBoxPartition n * freeBoxPartition n)) ?_
  refine weightSum_exchange (J := boxCoupling n) 0 (inside U n)
    (A := bulkRead ⁻¹' ((cylinder a ∩ cylinder b) ∩ cylinder h))
    (B := bulkRead ⁻¹' cylinder h) (C := bulkRead ⁻¹' (cylinder h ∩ cylinder b))
    (D := bulkRead ⁻¹' (cylinder a ∩ cylinder h)) ?_ ?_ ?_
  · intro σ hσ τ hτ
    exact ⟨⟨read_splice_boundary U h σ τ hσ.2 hτ, read_splice_out hc b σ τ hσ.1.2⟩,
      read_splice_in ha a τ σ hσ.1.1, read_splice_boundary U h τ σ hτ hσ.2⟩
  · intro σ hσ τ hτ
    exact ⟨⟨⟨read_splice_in ha a σ τ hτ.1, read_splice_out hc b σ τ hσ.2⟩,
      read_splice_boundary U h σ τ hσ.1 hτ.2⟩, read_splice_boundary U h τ σ hτ.2 hσ.1⟩
  · intro σ hσ τ hτ
    exact cut_of_agree hb h σ τ hσ.2 hτ

theorem Boundary.separates (hb : Boundary U H) (ν : CriticalState)
    (ha : ∀ i ∈ A, i ∈ U) (hc : ∀ i ∈ B, i ∉ U) : Separates ν.val A H B := by
  intro a h b
  have ht := (tendsto_triple ν a h b).mul (tendsto_eventProb ν (cylinder_local h)
    (measurableSet_cylinder h))
  exact tendsto_nhds_unique ht
    (((tendsto_pair ν a h).mul (tendsto_pair ν h b)).congr
      fun n => (hb.exchange ha hc n a h b).symm)

end UniqueCFT.Transfer
end

