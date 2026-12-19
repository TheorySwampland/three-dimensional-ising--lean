module

public import StressTensor.IsingIII.Conservation.Critical.Finite
import NonzeroQFT.BalancedLowerActual
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Contact cancellation in the free-boundary state

Finite observations are continuous on the spin configuration space.
Consequently exact finite-box cancellation passes to any local weak
limit, including the critical state. This argument uses no correlation
decay or translation symmetry.
-/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Conservation.Lattice

open Filter MeasureTheory QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (extendBoxConfig freeBoxLaw freeBoxMass freeBoxMass_nonneg criticalBeta_pos)
open scoped Topology

variable {β : ℝ} {m : ℕ} {F : Reading} {S : Finset Loc}

private theorem continuous_reading (hr : Reads S F) : Continuous F := by
  let restrict (σ : State) : ↥S → Bool := fun p => σ p.val
  let widen (η : ↥S → Bool) : State := fun p => if hp : p ∈ S then η ⟨p, hp⟩ else false
  have hr' : Continuous restrict := continuous_pi fun p => continuous_apply p.val
  have hw : Continuous (F ∘ widen) := continuous_of_discreteTopology
  have eq : F = (F ∘ widen) ∘ restrict := by
    funext σ
    exact hr _ _ (fun p hp => by simp [widen, restrict, hp])
  rw [eq]
  exact hw.comp hr'

private theorem integral_eq_zero (hc : Contact β m F) {r : ℕ} (h : m + 2 ≤ r) :
    (∫ σ, F σ ∂(freeBoxLaw β r).toMeasure) = 0 := by
  change (∫ σ, F σ ∂Measure.sum (fun τ :
      ConstructiveQFT.Model.Ising3D.ScalingLimit.BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
  simp only [ENNReal.toReal_ofReal (freeBoxMass_nonneg β r _), smul_eq_mul]
  change (∑ σ : BoxConfig r,
    weight β .free σ / (∑ τ : BoxConfig r, weight β .free τ) * F (extendBoxConfig σ)) = 0
  simp only [div_mul_eq_mul_div, mul_comm (weight β .free _) (F _), ← Finset.sum_div]
  rw [free_sum_contact hc h, zero_div]

/-- Any finite reading with all conditional numerators zero has mean
zero under the free-boundary state at the same inverse temperature. -/
theorem free_contact {ν : ProbabilityMeasure SpinConfiguration} (hν : IsFreeBoundaryState β ν)
    (hr : Reads S F) (hc : Contact β m F) :
    (∫ σ, F σ ∂ν.toMeasure) = 0 := by
  have ht : Tendsto (freeBoxLaw β) atTop (𝓝 ν) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState.tendsto_freeBoxLaw hν
  have hf : Tendsto (fun r => ∫ σ, F σ ∂(freeBoxLaw β r).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂ν.toMeasure)) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
      (BoundedContinuousFunction.mkOfCompact ⟨F, continuous_reading hr⟩)
  apply tendsto_nhds_unique hf
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (m + 2)] with r h
  exact (integral_eq_zero hc h).symm

theorem critical_contact (ν : CriticalState) (hr : Reads S F) (hc : Contact criticalBeta m F) :
    (∫ σ, F σ ∂ν.val.toMeasure) = 0 :=
  free_contact ν.property hr hc

private theorem response_local {J : Fin 3 → Reading} {G : Reading}
    (hJ : ∀ i, Reads (cube m) (J i)) (hG : Reads S G) (V : Finset Loc) (v : Loc → ℝ) :
    ∃ T : Finset Loc, Reads T (response J G V v) := by
  let U (p : Loc) := (cube m).image (fun x => p + x) ∪
    Finset.univ.biUnion (fun i : Fin 3 => (cube m).image (fun x => p + (axis i + x)))
  refine ⟨S ∪ V.biUnion U, ?_⟩
  intro σ τ he
  rw [response, response, hG σ τ (fun p hp => he p (Finset.mem_union_left _ hp))]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hU : ∀ z ∈ U p, σ z = τ z := fun z hz =>
    he z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hz⟩))
  congr 1
  unfold translate divergence
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  · apply hJ i
    intro x hx
    exact hU _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨i, hi, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩))
  · apply hJ i
    intro x hx
    exact hU _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩))

/-- The relative contact test implies the exact response identity at
any positive inverse temperature in a free-boundary state. -/
theorem free_of_relative (h : RelativeContact) {ν : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) (hb : 0 < β) {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact β m (divergence J))
    {V : Finset Loc} {G : Reading} {v : Loc → ℝ} (hG : Reads S G)
    (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.toMeasure) = 0 := by
  obtain ⟨L, hL⟩ := h hb hJ hc hG hv hf
  obtain ⟨T, hT⟩ := response_local hJ hG V v
  exact free_contact hν hT hL

/-- For a critical state the relative translation response vanishes
with independently chosen constants near disjoint probe regions. -/
theorem critical_of_relative (h : RelativeContact) (ν : CriticalState) {J : Fin 3 → Reading}
    (hJ : ∀ i, Reads (cube m) (J i)) (hc : Contact criticalBeta m (divergence J))
    {V : Finset Loc} {G : Reading} {v : Loc → ℝ} (hG : Reads S G)
    (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.val.toMeasure) = 0 :=
  free_of_relative h ν.property criticalBeta_pos hJ hc hG hv hf

end StressTensor.IsingIII.Conservation.Lattice
