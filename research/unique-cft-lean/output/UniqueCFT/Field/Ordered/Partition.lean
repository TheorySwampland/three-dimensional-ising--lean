module

public import UniqueCFT.Field.Ordered.Sorting
public import NonzeroQFT.InsertionDenseWeights
import Mathlib.Tactic.Ring

/-! Smooth partitions of an ordered half-space test. Keeping precisely
the pieces whose supports can be ordered changes the coefficient only
near coincident times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Metric Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
open scoped Topology Classical

abbrev HalfProbe := Probe (coordinateFieldMirror 0)

variable {n : ℕ} {f : Fin n → HalfProbe} {K : Fin n → Set (Point 2)} {r : ℝ}

def pieces (P : ∀ i, ProbePartition (f i) (K i) r) (a : PartitionChoice P)
    (i : Fin n) : RealTest :=
  (partitionProbes P a i).val

def weights (P : ∀ i, ProbePartition (f i) (K i) r) (a : PartitionChoice P) : ℂ :=
  if Sortable (pieces P a) then partitionCoefficient P a else 0

theorem pieces_coefficient (P : ∀ i, ProbePartition (f i) (K i) r)
    (c : PartitionChoice P → ℂ) (x : Config 2 n) :
    coefficient (pieces P) c x = denseCoefficient (partitionProbes P) c x := by
  simp only [coefficient, pieces, tensor, Complex.ofReal_prod, denseCoefficient]

theorem pieces_bound (P : ∀ i, ProbePartition (f i) (K i) r) (x : Config 2 n) :
    ‖coefficient (pieces P) (weights P) x‖ ≤ ∏ i, ‖(f i).val.toBoundedContinuousFunction‖ := by
  rw [pieces_coefficient]
  exact norm_denseCoefficient_partition_masked_le P (fun a => Sortable (pieces P a)) x

theorem pieces_support (P : ∀ i, ProbePartition (f i) (K i) r)
    {x : Config 2 n} (hx : x ∉ Set.pi univ K) : coefficient (pieces P) (weights P) x = 0 := by
  rw [pieces_coefficient]
  exact denseCoefficient_partition_eq_zero_of_notMem P _ hx

theorem pieces_unmasked (P : ∀ i, ProbePartition (f i) (K i) r) (x : Config 2 n) :
    coefficient (pieces P) (partitionCoefficient P) x =
      ((∏ i, (P i).approximationTest (x i) : ℝ) : ℂ) := by
  rw [pieces_coefficient, denseCoefficient_partition_eq_prod]
  apply congrArg Complex.ofReal
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [(P i).approximationTest_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [ProbePartition.coefficient]
  ring

theorem pieces_tendsto {r : ℕ → ℝ} (hK : ∀ i, IsCompact (K i))
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (hball : ∀ j i x, x ∈ tsupport (⇑(f i).val) → closedBall x (r j) ⊆ K i)
    (P : ∀ j i, ProbePartition (f i) (K i) (r j))
    (x : Config 2 n) (hx : Function.Injective (fun i => x i 0)) :
    Tendsto (fun j => coefficient (pieces (P j)) (weights (P j)) x)
      atTop (𝓝 (tensor (fun i => (f i).val) x)) := by
  have hone (i : Fin n) : Tendsto (fun j => (P j i).approximationTest (x i))
      atTop (𝓝 ((f i).val (x i))) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, he⟩ := exists_uniform_approximation_radius (f i) (hK i) (half_pos hε)
    filter_upwards [ht.eventually_lt_const hδ] with j hj
    rw [Real.dist_eq]
    exact (he (hr j) hj (hball j i) _ _).trans_lt (half_lt_self hε)
  refine ((Complex.continuous_ofReal.tendsto _).comp
    (tendsto_finsetProd Finset.univ fun i _ => hone i)).congr' ?_
  filter_upwards [eventually_sortable (x := x) hx ht] with j hj
  rw [Function.comp_apply, ← pieces_unmasked (P j) x]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset (PartitionChoice (P j))) = _)
    fun a _ => ?_
  by_cases h : Sortable (pieces (P j) a)
  · simp only [weights, ite_eq_left h]
  · have hz : ∏ i, pieces (P j) a i (x i) = 0 := by
      by_contra hne
      refine h (hj _ (fun i => Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i))
        fun i => ⟨(P j i).center (a i), ?_⟩)
      exact closure_minimal ((P j i).unit_bump (a i)).support isClosed_closedBall
    simp only [tensor, hz, Complex.ofReal_zero, mul_zero]

end UniqueCFT.OrderedTest
end
