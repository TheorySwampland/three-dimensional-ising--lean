module

public import UniqueCFT.Conformal.Domain.Energy
public import UniqueCFT.Conformal.Domain.Frame

/-! Time smearing of spatial fields under a common heat estimate.
The spatial fields only need to be defined on positive-heat vectors.
The resulting spacetime operator has a canonical realization on the
Hamiltonian domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open MeasureTheory Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {S : Heat U} {β C : ℝ}

namespace HeatField

variable (A : HeatField S β C)

/-- The value assigned outside the Hamiltonian domain is immaterial. -/
def realization (x : E) : E := limUnder atTop (fun n => A.value (scale n) x)

theorem tendsto_realization (hC : 0 ≤ C) (hβ : β < 1) {x : E}
    (hx : x ∈ U.generatorDomain) :
    Tendsto (fun n => A.value (scale n) x) atTop (𝓝 (A.realization x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (A.cauchy hC hβ hx))

theorem energy_bound (hC : 0 ≤ C) (hβ : β < 1) :
    EnergyBound U.generatorDomain (energy U) A.realization :=
  A.bound_of_limit hC hβ fun _ hx => A.tendsto_realization hC hβ hx

end HeatField

/-- The real-time integrand with a positive heat regulator on the vector. -/
def heatedSlice (U : OneParameterUnitaryGroup E) (S : Heat U)
    (A : ℝ → E → E) (t : ℝ) (x : E) (s : ℝ) : E :=
  U.U s (A s (S.T t (U.U (-s) x)))

/-- A slice estimate with a time-integrable coefficient. -/
structure SliceEstimate (S : Heat U) (A : ℝ → E → E) (β : ℝ) (b : ℝ → ℝ) : Prop where
  integrable : Integrable b
  nonneg : ∀ s, 0 ≤ b s
  measurable : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, AEStronglyMeasurable (heatedSlice U S A t x)
  sub : ∀ s, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y,
    A s (S.T t (x - y)) = A s (S.T t x) - A s (S.T t y)
  bound : ∀ s, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x, ‖A s (S.T t x)‖ ≤ b s * t ^ (-β) * ‖x‖

namespace SliceEstimate

variable {A : ℝ → E → E} {b : ℝ → ℝ} (h : SliceEstimate S A β b)

include h in
theorem pointwise (s : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : E) :
    ‖heatedSlice U S A t x s‖ ≤ b s * t ^ (-β) * ‖x‖ := by
  rw [heatedSlice, norm_orbit]
  simpa only [norm_orbit] using h.bound s t ht (U.U (-s) x)

include h in
theorem integrable_slice {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (x : E) :
    Integrable (heatedSlice U S A t x) :=
  ((h.integrable.mul_const (t ^ (-β))).mul_const ‖x‖).mono' (h.measurable t ht x)
    (Eventually.of_forall fun s => h.pointwise s ht x)

/-- Smearing in time preserves the short-time heat exponent. -/
def spacetime (h : SliceEstimate S A β b) : HeatField S β (∫ s, b s) where
  value t x := ∫ s : ℝ, heatedSlice U S A t x s
  sub t ht x y := by
    rw [← integral_sub (h.integrable_slice ht x) (h.integrable_slice ht y)]
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    dsimp only [heatedSlice]
    rw [(U.U (-s)).map_sub, h.sub s t ht, map_sub]
  step t ht ht' x := by
    apply integral_congr_ae
    refine Eventually.of_forall fun s => ?_
    simp only [heatedSlice, S.add t t ht.le ht.le, S.commute t ht.le]
  bound t ht x := by
    rw [← integral_mul_const, ← integral_mul_const]
    refine (norm_integral_le_integral_norm _).trans ?_
    exact integral_mono (h.integrable_slice ht x).norm
      ((h.integrable.mul_const _).mul_const _) fun s => h.pointwise s ht x

theorem energy_bound (hβ : β < 1) :
    EnergyBound U.generatorDomain (energy U) h.spacetime.realization :=
  h.spacetime.energy_bound (integral_nonneg h.nonneg) hβ

end SliceEstimate
end UniqueCFT.Diamond.Domain
end
