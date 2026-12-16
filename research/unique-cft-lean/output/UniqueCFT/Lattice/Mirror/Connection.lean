module

public import UniqueCFT.Lattice.Mirror.Residual
public import UniqueCFT.Lattice.Mixing.Expansion
public import UniqueCFT.Lattice.Mixing.Sector
public import UniqueCFT.Lattice.Cluster.Monotone

/-! The folded FK connection probabilities. Agreement grows with the
chosen set, while disagreement shrinks. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Mixing

variable (M : FoldedGraph V E)

/-- Relative mass of a fixed choice of agreement sites. -/
def typeMass (S : Finset V) : ℝ :=
  partition (doubled M.half) (S ∪ M.plane) * partition (doubled M.half) (M.side \ S)

/-- Average over all assignments of sites to agreement and disagreement. -/
def sectorAvg (F : Finset V → ℝ) : ℝ :=
  (∑ S ∈ M.side.powerset, typeMass M S * F S) / sectorMass M

/-- Agreement FK crossing probability given the agreement sites. -/
def agreeAt (U W S : Finset V) :=
  fkConnection (doubled M.half) (S ∪ M.plane) U W

/-- Disagreement FK crossing probability given the agreement sites. -/
def disagreeAt (U W S : Finset V) :=
  fkConnection (doubled M.half) (M.side \ S) U W

/-- Probability of a crossing by an agreement cluster. -/
def agree (U W : Finset V) := sectorAvg M (agreeAt M U W)

/-- Probability of a crossing by a disagreement cluster. -/
def disagree (U W : Finset V) := sectorAvg M (disagreeAt M U W)

theorem typeMass_pos (S : Finset V) : 0 < typeMass M S :=
  mul_pos (Z_pos _ _) (Z_pos _ _)

theorem typeMass_sum : (∑ S ∈ M.side.powerset, typeMass M S) = sectorMass M := rfl

theorem sectorAvg_nonneg {F : Finset V → ℝ} (hF : ∀ S, 0 ≤ F S) :
    0 ≤ sectorAvg M F :=
  div_nonneg (Finset.sum_nonneg fun S _ => mul_nonneg (typeMass_pos M S).le (hF S))
    (sectorMass_pos M).le

theorem sectorAvg_mono {F H : Finset V → ℝ} (h : ∀ S ⊆ M.side, F S ≤ H S) :
    sectorAvg M F ≤ sectorAvg M H :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun S hS =>
    mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (typeMass_pos M S).le)
    (sectorMass_pos M).le

theorem sectorAvg_add (F H : Finset V → ℝ) :
    sectorAvg M (fun S => F S + H S) = sectorAvg M F + sectorAvg M H := by
  simp only [sectorAvg, mul_add, Finset.sum_add_distrib, add_div]

theorem sectorAvg_one : sectorAvg M (fun _ => 1) = 1 := by
  simp only [sectorAvg, mul_one, typeMass_sum, div_self (sectorMass_pos M).ne']

theorem agree_nonneg (U W : Finset V) : 0 ≤ agree M U W :=
  sectorAvg_nonneg M (fun _ => fkConnection_nonneg _ _ _ _)

theorem disagree_nonneg (U W : Finset V) : 0 ≤ disagree M U W :=
  sectorAvg_nonneg M (fun _ => fkConnection_nonneg _ _ _ _)

theorem sectorAvg_negative {F H : Finset V → ℝ} (hf : ∀ S, 0 ≤ F S) (hh : ∀ S, 0 ≤ H S)
    (mf : Monotone F) (mh : Antitone H) :
    sectorAvg M (fun S => F S * H S) ≤ sectorAvg M F * sectorAvg M H := by
  have h : sectorMass M * (∑ S ∈ M.side.powerset, typeMass M S * (F S * H S)) ≤
      (∑ S ∈ M.side.powerset, typeMass M S * H S) *
        ∑ S ∈ M.side.powerset, typeMass M S * F S := by
    rw [← typeMass_sum]
    simpa only [sectorWeight, Finset.union_empty, typeMass, partition] using
      sector_negative (doubled M.half) (doubled M.half) M.side M.plane ∅ F H hf hh mf mh
  have hz := sectorMass_pos M
  rw [sectorAvg, sectorAvg, sectorAvg, div_mul_div_comm]
  apply (div_le_div_iff₀ hz (mul_pos hz hz)).mpr
  rw [← mul_assoc, mul_comm _ (sectorMass M), ← mul_assoc, mul_comm (∑ S ∈ M.side.powerset, typeMass M S * F S)]
  exact mul_le_mul_of_nonneg_right h hz.le

/-- Opposite monotonicities give a product bound without any
monotonicity assumption on the vacuum current itself. -/
theorem crossing_product
    (U W X Y : Finset V) :
    sectorAvg M (fun S => agreeAt M U W S * disagreeAt M X Y S) ≤
      agree M U W * disagree M X Y := by
  apply sectorAvg_negative M (F := agreeAt M U W) (H := disagreeAt M X Y)
    (fun _ => fkConnection_nonneg _ _ _ _) (fun _ => fkConnection_nonneg _ _ _ _)
  · exact fun _ _ h => fkConnection_mono _ (Finset.union_subset_union h (Finset.Subset.refl _)) _ _
  · exact fun _ _ h => fkConnection_mono _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) h) _ _

end UniqueCFT.Mirror
end
