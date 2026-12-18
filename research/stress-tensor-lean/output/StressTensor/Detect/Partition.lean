module

public import UniqueCFT.Field.Ordered.Partition
import UniqueCFT.Field.Ordered.Difference
import NonzeroQFT.InsertionDenseSeparation
import Mathlib.Topology.MetricSpace.Thickening

/-! Localized ordered approximation. The Wick estimate in the ordered
test construction controls the discarded diagonals. Keeping the balls
of the positive partition records which chamber contains each piece. -/

@[expose] public section
noncomputable section
namespace StressTensor.Detect

open Set Metric Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.OrderedTest
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {V : Set (Point 2)}

structure Window (V : Set (Point 2)) (f : RealTest) : Prop where
  compact : HasCompactSupport ⇑f
  nonneg : ∀ x, 0 ≤ f x
  ball : ∃ (c : Point 2) (δ : ℝ), 0 < δ ∧
    tsupport ⇑f ⊆ closedBall c δ ∧ closedBall c δ ⊆ V

/-- Any continuous linear measurement of a power which does not vanish
detects a strictly ordered tuple of nonnegative small windows in the
same open set. The empty tuple is allowed. -/
theorem exists_sortable (hμ : IsSubsequentialScalingLimit ν p a μ)
    {g : RealTest} (hg : HasCompactSupport ⇑g) (hv : tsupport ⇑g ⊆ V)
    (hV : IsOpen V) (hpos : ∀ x ∈ V, 0 < x 0) (n : ℕ)
    (L : Lp ℂ 2 μ.toMeasure →L[ℂ] ℂ)
    (hn : L (monomial hμ (fun _ : Fin n => g)) ≠ 0) :
    ∃ f : Fin n → RealTest, Sortable f ∧ (∀ i, Window V (f i)) ∧
      L (monomial hμ f) ≠ 0 := by
  let f (i : Fin n) : HalfProbe := ⟨g, hg, fun x hx => by
    by_contra hne
    exact not_lt_of_ge hx (hpos x (hv (subset_tsupport _ hne)))⟩
  obtain ⟨R, hR, hsub⟩ := hg.isCompact.exists_cthickening_subset_open hV hv
  let K (i : Fin n) := cthickening R (tsupport ⇑g)
  have hK (i) : IsCompact (K i) := hg.isCompact.cthickening
  let r (j : ℕ) := min R ((1 / 2 : ℝ) ^ j)
  have hr (j : ℕ) : 0 < r j := lt_min hR (pow_pos (by norm_num) _)
  have ht : Tendsto r atTop (𝓝 0) := squeeze_zero (fun j => (hr j).le)
    (fun _ => min_le_right _ _)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hb (j : ℕ) (i : Fin n) (x : Point 2) (hx : x ∈ tsupport ⇑(f i).val) :
      closedBall x (r j) ⊆ K i :=
    (closedBall_subset_closedBall (min_le_left ..)).trans (closedBall_subset_cthickening hx R)
  let P (j : ℕ) (i : Fin n) : ProbePartition (f i) (K i) (r j) :=
    Classical.choice (exists_probePartition (f i) (hK i)
      (fun x hx => hpos x (hsub hx)) (hr j) (hb j i))
  have htarget (x : Config 2 n) (hx : x ∉ Set.pi univ K) :
      tensor (fun _ : Fin n => g) x = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ K i := by
      simpa only [Set.mem_pi, mem_univ, true_implies, not_forall] using hx
    have hz : g (x i) = 0 := by
      by_contra hne
      exact hi (hb 0 i _ (subset_tsupport _ hne) (mem_closedBall_self (hr _).le))
    rw [tensor, Finset.prod_eq_zero (Finset.mem_univ i) hz, Complex.ofReal_zero]
  have hc (j : ℕ) (b : PartitionChoice (P j)) (i : Fin n) :
      HasCompactSupport ⇑(pieces (P j) b i) := (partitionProbes (P j) b i).property.1
  have hw (j : ℕ) (b : PartitionChoice (P j)) (i : Fin n) :
      Window V (pieces (P j) b i) :=
    ⟨hc j b i, ((P j i).unit_bump (b i)).nonneg, _, _, hr j,
      closure_minimal ((P j i).unit_bump (b i)).support isClosed_closedBall,
      (hb j i _ ((P j i).center_mem (b i))).trans hsub⟩
  have hl := tendsto_combination hμ (fun j => pieces (P j)) (fun j => weights (P j))
    (fun _ : Fin n => g) (fun _ => hg) hc (fun j => pieces_bound (P j)) (isCompact_univ_pi hK)
    (fun j _ hx => pieces_support (P j) hx) htarget (pieces_tendsto hK hr ht hb P)
  by_contra he
  apply hn
  refine tendsto_nhds_unique ((L.continuous.tendsto _).comp hl)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun j => Eq.symm ?_))
  rw [Function.comp_apply, combination, map_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul]
  by_cases hs : Sortable (pieces (P j) b)
  · rw [show L (monomial hμ (pieces (P j) b)) = 0 from
          by_contra fun h => he ⟨_, hs, hw j b, h⟩, smul_zero]
  · simp [weights, hs]

end StressTensor.Detect
end
