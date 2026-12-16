module

public import UniqueCFT.Field.Ordered.Partition
public import UniqueCFT.Field.Ordered.Difference
import NonzeroQFT.InsertionDenseSeparation

/-! Unordered compact half-space polynomials are limits of strictly
ordered ones. The approximants are supported on a common compact set
and converge off the null set of coincident times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.OrderedTest

open Set Metric Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}

theorem monomial_mem (hμ : IsSubsequentialScalingLimit ν p a μ) (g : Fin n → RealTest)
    (hc : ∀ i, HasCompactSupport (⇑(g i))) (hp : ∀ i, tsupport (⇑(g i)) ⊆ positiveTime) :
    monomial hμ g ∈ (Submodule.span ℂ (vectors hμ)).topologicalClosure := by
  let f (i : Fin n) : HalfProbe := ⟨g i, hc i, fun x hx => by
    by_contra hne
    exact not_lt_of_ge hx (hp i (subset_tsupport _ hne))⟩
  choose K hK hpos R hR hroom using fun i =>
    exists_partition_compact_room (f i) (fun _ hx => hp i hx)
  obtain ⟨R₀, hR₀, hle⟩ := exists_pos_le_finite hR
  let r (j : ℕ) := min R₀ ((1 / 2 : ℝ) ^ j)
  have hr (j : ℕ) : 0 < r j := lt_min hR₀ (pow_pos (by norm_num) _)
  have ht : Tendsto r atTop (𝓝 0) := squeeze_zero (fun j => (hr j).le)
    (fun _ => min_le_right _ _)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hb (j : ℕ) (i : Fin n) (x : Point 2) (hx : x ∈ tsupport (⇑(f i).val)) :
      closedBall x (r j) ⊆ K i :=
    (closedBall_subset_closedBall ((min_le_left ..).trans (hle i))).trans (hroom i x hx)
  let P (j : ℕ) (i : Fin n) :=
    Classical.choice (exists_probePartition (f i) (hK i) (hpos i) (hr j) (hb j i))
  have htarget (x : Config 2 n) (hx : x ∉ Set.pi univ K) : tensor g x = 0 := by
    obtain ⟨i, hi⟩ : ∃ i, x i ∉ K i := by
      simpa only [Set.mem_pi, mem_univ, true_implies, not_forall] using hx
    have hz : g i (x i) = 0 := by
      by_contra hne
      exact hi (hb 0 i _ (subset_tsupport _ hne) (mem_closedBall_self (hr _).le))
    rw [tensor, Finset.prod_eq_zero (Finset.mem_univ i) hz, Complex.ofReal_zero]
  have hc' (j : ℕ) (b : PartitionChoice (P j)) (i : Fin n) :
      HasCompactSupport (⇑(pieces (P j) b i)) := (partitionProbes (P j) b i).property.1
  have hv := tendsto_combination hμ (fun j => pieces (P j)) (fun j => weights (P j))
    g hc hc' (fun j => pieces_bound (P j)) (isCompact_univ_pi hK)
    (fun j _ hx => pieces_support (P j) hx) htarget (pieces_tendsto hK hr ht hb P)
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hv
    (Eventually.of_forall fun j => Submodule.le_topologicalClosure _ ?_)
  refine Submodule.sum_mem _ fun b _ => ?_
  by_cases hs : Sortable (pieces (P j) b)
  · refine Submodule.smul_mem _ _ (Submodule.subset_span
      (sortable_mem hμ (hc' j b) ?_ hs))
    exact fun i x hx => hpos i x ((P j i).bump_tsupport (b i) hx)
  · simp [weights, hs]

theorem power_mem (hμ : IsSubsequentialScalingLimit ν p a μ) {f : RealTest}
    (hf : HasCompactSupport (⇑f)) (hp : tsupport (⇑f) ⊆ positiveTime) (n : ℕ) :
    ∃ u ∈ (Submodule.span ℂ (vectors hμ)).topologicalClosure,
      u =ᵐ[μ.toMeasure] fun ω => ((ω f : ℂ) ^ n) := by
  refine ⟨_, monomial_mem hμ (fun _ : Fin n => f) (fun _ => hf) (fun _ => hp), ?_⟩
  simpa only [Fin.prod_const, Complex.ofReal_pow] using monomial_ae hμ (fun _ : Fin n => f)

end UniqueCFT.OrderedTest
end
