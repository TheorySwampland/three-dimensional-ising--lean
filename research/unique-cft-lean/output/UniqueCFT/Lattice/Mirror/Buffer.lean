module

public import UniqueCFT.Lattice.Mirror.Connection
public import UniqueCFT.Lattice.Cluster.Current

/-! Removing the agreement components of a vacuum current can spoil a
buffer around a target. Completing that current to FK bounds the loss
even when the desired disagreement crossing is very rare. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing
open scoped Classical

variable (M : FoldedGraph V E)

/-- The disagreement crossing weighted by the partition function of
the graph in which it occurs. -/
def crossingMass (g : Graph V E) (U W T : Finset V) : ℝ :=
  partition g T * fkConnection g T U W

/-- Keep only those exposures for which the prescribed buffer survives. -/
def protectedMass (Z U W : Finset V) : ℝ :=
  conv (fun S => planeAvg (doubled M.half) M.plane S (fun A =>
    if Disjoint A Z then 1 else 0)) (crossingMass (doubled M.half) U W) M.side

/-- Only the doubled zero-field partition functions on the unexposed
graph remain in the conditional law of disagreement sites. -/
theorem protectedMass_eq (Z U W : Finset V) :
    protectedMass M Z U W =
      ∑ A ∈ M.side.powerset, if Disjoint A Z then
        markedMass (doubled M.half) M.plane A *
          conv (partition (doubled M.half)) (crossingMass (doubled M.half) U W) (M.side \ A)
        else 0 := by
  rw [protectedMass, planeAvg_conv _ M.disjoint, conv]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases h : Disjoint A Z <;> simp [h]

/-- The current may destroy a buffer only if the completed FK
configuration connects that buffer to the mirror. -/
theorem buffer_survives (g : Graph V E) (P S Z : Finset V) :
    partition g (S ∪ P) ≤
      planeAvg g P S (fun A => if Disjoint A Z then 1 else 0) +
        partition g (S ∪ P) * fkConnection g (S ∪ P) P Z := by
  refine le_trans ?_ (add_le_add_right (currentConnection_le_fkConnection g (S ∪ P) P Z) _)
  rw [partition, Graph.Z, planeAvg, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have hmass := g.mass_nonneg (S ∪ P) 0 n
  by_cases h : Disjoint (g.reached (occupied n) P \ P) Z
  · simp only [h, ite_true, mul_one, le_add_iff_nonneg_right]
    exact mul_nonneg hmass (by split <;> norm_num)
  · obtain ⟨x, hx, hxZ⟩ := Finset.not_disjoint_iff.mp h
    obtain ⟨y, hy, hxy⟩ := g.mem_reached.mp (Finset.mem_sdiff.mp hx).1
    have he : fkConnects g P Z (occupied n) :=
      ⟨y, hy, x, hxZ, g.mem_cluster.mp hxy⟩
    simp [he, h]

/-- The error involves a simultaneous crossing in the two different
sectors. This avoids a division by the disagreement crossing probability. -/
theorem disagree_le_protected_add (Z U W : Finset V) :
    disagree M U W ≤ protectedMass M Z U W / sectorMass M +
      sectorAvg M (fun S => agreeAt M M.plane Z S * disagreeAt M U W S) := by
  rw [disagree, sectorAvg, sectorAvg, ← add_div, protectedMass, conv, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (sectorMass_pos M).le
  refine Finset.sum_le_sum fun S _ => ?_
  let g := doubled M.half
  let T := M.side \ S
  have hT : 0 ≤ crossingMass g U W T :=
    mul_nonneg (Graph.Z_pos _ _).le (fkConnection_nonneg _ _ _ _)
  have h := mul_le_mul_of_nonneg_right (buffer_survives g M.plane S Z) hT
  rw [add_mul] at h
  simp only [typeMass, agreeAt, disagreeAt, crossingMass, T, g] at h ⊢
  convert h using 1 <;> ring

/-- Preserving the whole buffer costs at most a factor two whenever
the agreement crossing to the mirror has probability at most one half. -/
theorem half_preserved
    {Z : Finset V} (hloss : agree M M.plane Z ≤ 1 / 2) (U W : Finset V) :
    disagree M U W ≤ 2 * (protectedMass M Z U W / sectorMass M) := by
  have h := (disagree_le_protected_add M Z U W).trans (add_le_add_right
    ((crossing_product M M.plane Z U W).trans
      (mul_le_mul_of_nonneg_right hloss (disagree_nonneg M U W))) _)
  linarith only [h]

/-- A crossing tested on the disagreement set of two independent,
undoubled replicas in a fixed domain. -/
def replicaCross (g : Graph V E) (D U W : Finset V) : ℝ :=
  let h := doubled g
  conv (partition h) (crossingMass h U W) D / conv (partition h) (partition h) D

theorem replica_normalizer_pos (g : Graph V E) (D : Finset V) :
    0 < conv (partition g) (partition g) D :=
  Finset.sum_pos (fun _ _ => mul_pos (Graph.Z_pos _ _) (Graph.Z_pos _ _))
    (Finset.powerset_nonempty D)

/-- The patch estimate only has to hold in subdomains where the buffer
is intact. Missing single-site endpoints are allowed. -/
theorem protectedMass_le (hm : Splits M) {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side)
    (Z U W : Finset V) {C : ℝ} (hc : 0 ≤ C)
    (hpatch : ∀ A ⊆ M.side, Disjoint A Z →
      replicaCross M.half (M.side \ A) U W ≤ C * M.full.domainCorr i j (M.side \ A)) :
    protectedMass M Z U W ≤
      C * (sectorMass M * (M.pairValue i j - M.pairValue i (M.flip j))) := by
  rw [protectedMass_eq, ← residual_pair M hm hi hj, Finset.mul_sum]
  refine Finset.sum_le_sum fun A hA => ?_
  by_cases h : Disjoint A Z
  · rw [ite_eq_left h]
    have hx := (div_le_iff₀ (replica_normalizer_pos (doubled M.half) (M.side \ A))).mp
      (hpatch A (Finset.mem_powerset.mp hA) h)
    refine (mul_le_mul_of_nonneg_left hx (markedMass_nonneg (doubled M.half) M.plane A)).trans_eq ?_
    unfold residualMass
    dsimp only
    ring
  · rw [ite_eq_right h]
    refine mul_nonneg hc (mul_nonneg (residualMass_nonneg _ _) ?_)
    unfold domainCorr
    split
    · exact M.full.corr_nonneg _ _ _
    · exact le_rfl

/-- Conditional two-replica comparison on the surviving domains
suffices to gain the full reflected difference, with no additive error. -/
theorem disagree_le_difference (hm : Splits M) {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side)
    (Z U W : Finset V) (hloss : agree M M.plane Z ≤ 1 / 2) {C : ℝ} (hc : 0 ≤ C)
    (hpatch : ∀ A ⊆ M.side, Disjoint A Z →
      replicaCross M.half (M.side \ A) U W ≤ C * M.full.domainCorr i j (M.side \ A)) :
    disagree M U W ≤ 2 * C * (M.pairValue i j - M.pairValue i (M.flip j)) := by
  rw [mul_assoc]
  refine (half_preserved M hloss U W).trans (mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (sectorMass_pos M)).mpr ?_) (by norm_num))
  refine (protectedMass_le M hm hi hj Z U W hc hpatch).trans_eq ?_
  ring

end UniqueCFT.Mirror
end
