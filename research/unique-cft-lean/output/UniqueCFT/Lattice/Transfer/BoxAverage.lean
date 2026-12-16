module

public import UniqueCFT.Lattice.Record.Reading
import Mathlib.Tactic.Ring

/-!
# Expectations decomposed by the plane and two reflected records
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Entropy
open scoped Classical

variable {n : ℕ} {k U V M : Finset PlaneSite} {Z : Finset ↥(box n)}

def boxAverage (hk : k ⊆ planeBox n) (p : Pattern k) (f : BoxConfig n → ℝ) : ℝ :=
  ∑ σ, ((if σ ∈ planeEvent n p then boxWeight n σ else 0) / planePinnedPartition hk p) * f σ

theorem boxAverage_sub (hk : k ⊆ planeBox n) (p : Pattern k) (f g : BoxConfig n → ℝ) :
    boxAverage hk p (fun σ => f σ - g σ) = boxAverage hk p f - boxAverage hk p g := by
  simp only [boxAverage, mul_sub, Finset.sum_sub_distrib]

theorem boxAverage_read {I : Type*} [Fintype I] (hk : k ⊆ planeBox n) (p : Pattern k)
    (r : BoxConfig n → I) (f : I → ℝ) :
    boxAverage hk p (fun σ => f (r σ)) =
      ∑ i, boxProb hk p {σ | r σ = i} * f i := by
  unfold boxAverage boxProb weightSum
  simp_rw [Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := I))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_eq_single_of_mem (r σ) (Finset.mem_univ _) ?_]
  · simp
  intro i _ hi
  simp [Ne.symm hi]

/-- The order of summation keeps the negative record and the inner
endpoint adjacent, allowing a matrix to act on that endpoint. -/
theorem boxAverage_paired (hk : k ⊆ planeBox n) (p : Pattern k)
    (f : Pattern M → Pattern V → Pattern Z → Pattern Z → Pattern U → ℝ) :
    boxAverage hk p (fun σ => f (readPlane n M σ) (readPlane n V σ)
      (readPattern Z σ) (readPattern Z (reverse n σ)) (readPlane n U σ)) =
      ∑ m, ∑ v, ∑ z, ∑ t, ∑ u, pairedMass hk p m z t u v * f m v z t u := by
  let r (σ : BoxConfig n) := (readPlane n M σ, readPlane n V σ,
    readPattern Z σ, readPattern Z (reverse n σ), readPlane n U σ)
  let g := fun i : Pattern M × Pattern V × Pattern Z × Pattern Z × Pattern U =>
    f i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  refine (boxAverage_read hk p r g).trans ?_
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun v _ =>
    Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun u _ => ?_
  have he : planeEvent n p ∩ {σ | r σ = (m,v,z,t,u)} = pairedEvent p m z t u v := by
    ext σ
    simp only [r, pairedEvent, fullEvent, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Prod.mk.injEq]
    change (σ ∈ planeEvent n p ∧ (σ ∈ planeEvent n m ∧ σ ∈ planeEvent n v ∧
      σ ∈ Mixing.patternEvent Z z ∧ reverse n σ ∈ Mixing.patternEvent Z t ∧
      σ ∈ planeEvent n u)) ↔ _
    tauto
  rw [boxProb, he]
  rfl

end UniqueCFT.Record
end
