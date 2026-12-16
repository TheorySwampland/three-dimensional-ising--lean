module

public import UniqueCFT.Lattice.Record.Layout

/-!
# Exact upper and lower shell amplitudes

The plane amplitude multiplied by a conditional upper-shell probability
is a positive vector. Its scalar products use the actual joint law of
the upper shell and its reflection. Summing the amplitudes reconstructs
the pinned finite-box matrix entries.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing Entropy
open scoped Classical

theorem sum_weightSum_fiber {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    (w : Ω → ℝ) (A : Set Ω) (r : Ω → Z) :
    ∑ z, weightSum w (A ∩ {σ | r σ = z}) = weightSum w A := by
  unfold weightSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hσ : σ ∈ A <;> simp [hσ]

theorem nonempty_of_weightSum_pos {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} {A : Set Ω} (h : 0 < weightSum w A) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty.mp hA] at h
  simp [weightSum] at h

variable {n : ℕ} {k U V M : Finset PlaneSite} {Y : Finset ↥(box n)}

/-- The law with the plane and the upper shell both specified. -/
def shellMass (hk : k ⊆ planeBox n) (p : Pattern k) (m : Pattern M)
    (z : Pattern Y) (u : Pattern U) (v : Pattern V) : ℝ :=
  weightSum (boxWeight n) (fullEvent n p u v m ∩ patternEvent Y z) / planePinnedPartition hk p

/-- The second shell is read after reflecting the lower half into the
upper one. -/
def pairedEvent (p : Pattern k) (m : Pattern M) (z z' : Pattern Y)
    (u : Pattern U) (v : Pattern V) : Set (BoxConfig n) :=
  (fullEvent n p u v m ∩ patternEvent Y z) ∩ (reverse n ⁻¹' patternEvent Y z')

def pairedMass (hk : k ⊆ planeBox n) (p : Pattern k) (m : Pattern M)
    (z z' : Pattern Y) (u : Pattern U) (v : Pattern V) : ℝ :=
  weightSum (boxWeight n) (pairedEvent p m z z' u v) / planePinnedPartition hk p

/-- Unnormalized with respect to the middle record. -/
def shellAmplitude (hk : k ⊆ planeBox n) (p : Pattern k) (m : Pattern M)
    (z : Pattern Y) (u : Pattern U) (v : Pattern V) : ℝ :=
  shellMass hk p m z u v / Real.sqrt (planePinnedTable hk p u v m)

theorem sum_shellMass (hk : k ⊆ planeBox n) (p : Pattern k) (m : Pattern M)
    (Y : Finset ↥(box n)) (u : Pattern U) (v : Pattern V) :
    ∑ z : Pattern Y, shellMass hk p m z u v = planePinnedTable hk p u v m := by
  unfold shellMass
  rw [← Finset.sum_div, planePinnedTable_weightSum]
  exact congrArg (fun a => a / planePinnedPartition hk p)
    (sum_weightSum_fiber (boxWeight n) (fullEvent n p u v m) (readPattern Y))

theorem pattern_local_of_subset {A B : Finset ↥(box n)} (h : A ⊆ B) (a : Pattern A) :
    EventLocal B (patternEvent A a) :=
  fun σ τ he => patternEvent_local A a σ τ (fun i hi => he i (h hi))

namespace Layout

variable (L : Layout n k U V M) (p : Pattern k) (m : Pattern M)
    (hY : Y ⊆ upper n) (z z' : Pattern Y) (u : Pattern U) (v : Pattern V)

include L hY in
theorem shellMass_pos : 0 < shellMass L.pins p m z u v := by
  have hp := L.table_pos p u v m
  rw [planePinnedTable_weightSum] at hp
  have hZ := planePinnedPartition_pos L.pins p
  rw [lt_div_iff₀ hZ, zero_mul] at hp
  obtain ⟨σ, hσ⟩ := nonempty_of_weightSum_pos hp
  let τ : BoxConfig n := fun i => if hi : i ∈ Y then z ⟨i, hi⟩ else σ i
  have hf : τ ∈ fullEvent n p u v m := by
    refine ((L.fixed p u v m).isLocal σ τ ?_).mp hσ
    intro i hi
    have hni : i ∉ Y := fun h => Finset.disjoint_left.mp (Grid.foldedBox n 0).disjoint
      (hY h) hi
    simp only [τ, dite_eq_right hni]
  have hz : τ ∈ patternEvent Y z := by
    change readPattern Y τ = z
    funext i
    simp only [readPattern, τ, dite_eq_left i.property]
  exact div_pos (weightSum_pos (fun σ => DSS.mass_pos _ _ σ) ⟨τ, hf, hz⟩) hZ

include L hY in
theorem shellAmplitude_pos : 0 < shellAmplitude L.pins p m z u v :=
  div_pos (L.shellMass_pos p m hY z u v) (Real.sqrt_pos.mpr (L.table_pos p u v m))

include L in
theorem sum_shellAmplitude (Y : Finset ↥(box n)) :
    ∑ z : Pattern Y, shellAmplitude L.pins p m z u v = Real.sqrt (planePinnedTable L.pins p u v m) := by
  have hp := L.table_pos p u v m
  unfold shellAmplitude
  rw [← Finset.sum_div, sum_shellMass, div_eq_iff (Real.sqrt_pos.mpr hp).ne',
    ← sq, Real.sq_sqrt hp.le]

include L hY in
theorem shellMass_mul :
    shellMass L.pins p m z u v * shellMass L.pins p m z' u v =
      planePinnedTable L.pins p u v m * pairedMass L.pins p m z z' u v := by
  rw [planePinnedTable_weightSum, shellMass, shellMass, pairedMass, pairedEvent,
    div_mul_div_comm, div_mul_div_comm, reflected_weight (L.fixed p u v m)
      (pattern_local_of_subset hY z) (pattern_local_of_subset hY z')]

include L hY in
theorem shellAmplitude_mul :
    shellAmplitude L.pins p m z u v * shellAmplitude L.pins p m z' u v =
      pairedMass L.pins p m z z' u v := by
  have hp := L.table_pos p u v m
  rw [shellAmplitude, shellAmplitude, div_mul_div_comm, ← sq, Real.sq_sqrt hp.le,
    L.shellMass_mul p m hY, mul_div_cancel_left₀ _ hp.ne']

include L in
/-- Actual matrix entries of the conditional quantum state, expanded
using a separate shell record on each side of the matrix. -/
theorem finiteJoint_eq_shell (Y : Finset ↥(box n)) (u' : Pattern U) (v' : Pattern V) :
    Mutual.finiteJoint (planePinnedLaw L.pins p) (planeBox n \ k) L.disjoint (u, v) (u', v') =
      ∑ m : Pattern M, (∑ z : Pattern Y, shellAmplitude L.pins p m z u v) *
        (∑ z : Pattern Y, shellAmplitude L.pins p m z u' v') := by
  rw [planePinnedJoint_apply L.pins p L.disjoint L.middle]
  simp only [L.sum_shellAmplitude]

end Layout
end UniqueCFT.Record
end
