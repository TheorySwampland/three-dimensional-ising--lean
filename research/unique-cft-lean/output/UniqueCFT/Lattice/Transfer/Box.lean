module

public import UniqueCFT.Entropy.Transfer.Pattern
public import UniqueCFT.Lattice.PlaneBlock
public import UniqueCFT.Lattice.Record.Exchange
public import UniqueCFT.Lattice.ExternalField.PinnedAverage
import NonzeroQFT.FreeObservable
import NonzeroQFT.FreeState

/-! Free-box event probabilities for finite records anywhere in the bulk. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Mixing QFTModel.Ising3D IsingI
open scoped Classical Topology

/-- The same nearest-neighbor coupling as in the free-box weight. -/
abbrev boxCoupling (n : ℕ) := Harnack.coupling (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.graph (box n))

/-- A deterministic extension permits using the same event on all boxes. -/
def bulkRead {n : ℕ} (σ : BoxConfig n) : SpinConfiguration :=
  fun i => if hi : i ∈ box n then σ ⟨i, hi⟩ else false

def eventWeight (n : ℕ) (E : Set SpinConfiguration) : ℝ :=
  Record.weightSum (ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS.mass (boxCoupling n) 0) (bulkRead ⁻¹' E)

def eventProb (n : ℕ) (E : Set SpinConfiguration) : ℝ :=
  eventWeight n E / freeBoxPartition n

variable {n : ℕ} {A B H : Finset Site}

theorem bulkRead_of_mem (σ : BoxConfig n) {i : Site} (hi : i ∈ box n) :
    bulkRead σ i = σ ⟨i, hi⟩ := by rw [bulkRead, dite_eq_left hi]

theorem eventProb_eq (n : ℕ) (E : Set SpinConfiguration) :
    eventProb n E = boxExpectation n criticalBeta .free
      (fun σ => E.indicator 1 (bulkRead σ)) := by
  simp only [eventProb, eventWeight, Record.weightSum, Set.mem_preimage, boxExpectation,
    Set.indicator_apply, Pi.one_apply, ite_mul, one_mul, zero_mul, freeBoxPartition,
    freeBoxWeight_mass, boxCoupling]

theorem tendsto_eventProb (ν : CriticalState) {E : Set SpinConfiguration}
    (h : EventLocal A E) (hE : MeasurableSet E) :
    Tendsto (fun n => eventProb n E) atTop (𝓝 (ν.val.toMeasure.real E)) := by
  obtain ⟨f, hf⟩ := h.indicator.exists_test
  have he : E.indicator (1 : SpinConfiguration → ℝ) =
      fun σ => f (fun i : ↥A => σ i.val) := by
    funext σ
    rw [Set.indicator_apply]
    exact congrFun hf σ
  have ht := ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_boxObservable
    ν.property A f
  rw [← integral_indicator_one hE, he]
  refine ht.congr' ?_
  filter_upwards [ConstructiveQFT.Model.Ising3D.ScalingLimit.eventually_subset_box A] with n hn
  rw [eventProb_eq, he]
  apply congrArg (boxExpectation n criticalBeta .free)
  funext σ
  rw [dite_eq_left hn]
  apply congrArg f
  funext i
  exact (bulkRead_of_mem σ (hn i.property)).symm

theorem cylinder_local (a : Pattern A) : EventLocal A (cylinder a) :=
  patternEvent_local _ _

theorem inter_local {E F : Set SpinConfiguration} (he : EventLocal A E)
    (hf : EventLocal B F) : EventLocal (A ∪ B) (E ∩ F) :=
  fun σ τ h => and_congr (he σ τ (fun i hi => h i (Finset.mem_union_left _ hi)))
    (hf σ τ (fun i hi => h i (Finset.mem_union_right _ hi)))

theorem tendsto_pair (ν : CriticalState) (a : Pattern A) (b : Pattern B) :
    Tendsto (fun n => eventProb n (cylinder a ∩ cylinder b)) atTop
      (𝓝 (Entropy.Transfer.pair ν.val A B a b)) :=
  tendsto_eventProb ν (inter_local (cylinder_local a) (cylinder_local b))
    ((measurableSet_cylinder a).inter (measurableSet_cylinder b))

theorem tendsto_triple (ν : CriticalState) (a : Pattern A) (h : Pattern H) (b : Pattern B) :
    Tendsto (fun n => eventProb n ((cylinder a ∩ cylinder b) ∩ cylinder h)) atTop
      (𝓝 (Entropy.Transfer.triple ν.val a h b)) :=
  tendsto_eventProb ν (inter_local (inter_local (cylinder_local a) (cylinder_local b))
    (cylinder_local h)) (((measurableSet_cylinder a).inter (measurableSet_cylinder b)).inter
      (measurableSet_cylinder h))

end UniqueCFT.Transfer
end
