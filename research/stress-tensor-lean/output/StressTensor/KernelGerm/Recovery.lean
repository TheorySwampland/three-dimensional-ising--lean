module

public import StressTensor.KernelGerm.Basic
public import UniqueCFT.Lattice.Transfer.DiskPrediction
import UniqueCFT.Field.Coupling.DenseUniv

/-! Compact interior tests are recovered by projections onto moving
spin records. This applies to an unbounded exterior without a tail bound
on an infinite spin configuration. Only a fixed compact support is needed
at any chosen accuracy. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le law limit_law)
open StressTensor.KernelScale (space)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A : ℕ → Finset Site} {U : Set (Point 2)}

theorem record_member {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Ω → SpinConfiguration} (hσ : MeasurePreserving σ P ν.val.toMeasure)
    {S : Finset Site} {F : SpinConfiguration → ℝ} (hf : SpinLocal S F)
    {v : Lp ℝ 2 P} (he : v =ᵐ[P] fun ω => F (σ ω)) :
    v ∈ spinSpace hσ S := by
  refine ⟨UniqueCFT.Transfer.record F, Lp.ext ?_⟩
  refine (recordMap_ae P (measurable_record hσ S) _).trans ?_
  filter_upwards [he] with ω hω
  exact (hf.factor (σ ω)).trans hω.symm

/-- The recovered vectors can be tested on any fixed compact subset
even when no single finite box captures the entire physical region. -/
theorem recovery (r : Realization ν p a μ) (hc : Covers a A U) :
    GermRecovery (bulkMap μ) (space μ U) (fun n => spinSpace (r.measure n) (A n)) := by
  intro x hx
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨k, f, G, C, hf, hG, hC, v, hv, hd⟩ :=
    Coupling.exists_cylinder U hx (show 0 < ε / 3 by positivity)
  let B := ⋃ i, tsupport ⇑(f i)
  have hb : IsCompact B := isCompact_iUnion fun i => (hf i).1
  have hbu : B ⊆ U := Set.iUnion_subset fun i => (hf i).2
  have hf' (i : Fin k) : HasCompactSupport ⇑(f i) ∧ tsupport ⇑(f i) ⊆ B :=
    ⟨(hf i).1, Set.subset_iUnion (fun j => tsupport ⇑(f j)) i⟩
  obtain ⟨T, F, u, ht, hl, _, hu, he⟩ := r.cylinder f hf' hG hC hv
  filter_upwards [hc B hb hbu, Metric.tendsto_nhds.mp hu _ (show 0 < ε / 3 by positivity)]
    with n hn hu'
  have hi : T n ⊆ A n := fun i h => hn _ (ht n i h)
  have hm := record_member (r.measure n) ((hl n).mono hi) (he n)
  refine (projection_best _ hm).trans_lt ((dist_triangle _ (bulkMap μ v) _).trans_lt ?_)
  rw [LinearIsometry.dist_map, dist_comm v x]
  linarith

/-- A bounded continuum event is recovered by bounded functions of the
actual sites and hence also almost surely on a further subsequence. -/
theorem recover_event (r : Realization ν p a μ) (hc : Covers a A U)
    {s : Set TemperedField} (hs : MeasurableSet[localField U] s) :
    ∃ (B : ℕ → SpinConfiguration → ℝ) (b : ℕ → Lp ℝ 2 (law μ))
        (e : Lp ℝ 2 μ.toMeasure),
      (∀ n, SpinLocal (A n) (B n)) ∧ (∀ n τ, |B n τ| ≤ 1) ∧
      (∀ n, b n =ᵐ[law μ] fun ω => B n (r.spin n ω)) ∧
      Tendsto b atTop (𝓝 (bulkMap μ e)) ∧
      bulkMap μ e =ᵐ[law μ] fun ω => s.indicator (fun _ => (1 : ℝ)) ω.1 := by
  let I := s.indicator (fun _ => (1 : ℝ))
  have hi : Measurable[localField U] I := measurable_const.indicator hs
  have hb (ξ : TemperedField) : |I ξ| ≤ 1 := by
    by_cases h : ξ ∈ s <;> simp [I, h]
  obtain ⟨e, he, _, heq⟩ := bounded_lpMeas (μ := μ.toMeasure) (localField_le U) zero_le_one hi hb
  have hb' : bulkMap μ e =ᵐ[law μ] fun ω => I ω.1 :=
    (Lp.coeFn_compMeasurePreserving e (limit_law μ)).trans
      ((limit_law μ).quasiMeasurePreserving.ae_eq_comp heq)
  have hh : ∀ᵐ ω ∂law μ, |bulkMap μ e ω| ≤ 1 :=
    hb'.mono fun ω h => (congrArg abs h).trans_le (hb _)
  choose B hB hm h using fun n => spin_projection_bounded (r.measure n) (A n) zero_le_one hh
  exact ⟨B, _, e, hB, hm, h, recovery r hc e he, hb'⟩

end StressTensor.KernelGerm
end
