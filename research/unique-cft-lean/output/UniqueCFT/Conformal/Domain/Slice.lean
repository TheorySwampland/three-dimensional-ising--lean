module

public import UniqueCFT.Conformal.Domain.SharpField

/-! A time-dependent family of spatial magnetic observables. The
positive-heat estimate is uniform over a compact interval. Continuity
at a fixed heat vector suffices for the real-time integral. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open MeasureTheory Filter Set GNS.Spectrum
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {S : Heat U} {hU : PositiveSpectrum U}
    {A : ℝ → E → E} {x : E} {t : ℝ}

theorem small_time (hx : x ∈ core S) : ∃ u ∈ Ioc (0 : ℝ) 1, ∃ y, S.T u y = x := by
  obtain ⟨u, hu, y, rfl⟩ := hx
  have hs : min u 1 ∈ Ioc (0 : ℝ) 1 := ⟨lt_min hu one_pos, min_le_right _ _⟩
  refine ⟨_, hs, S.T (u-min u 1) y, ?_⟩
  rw [← S.add _ _ hs.1.le (sub_nonneg.mpr (min_le_left _ _)), add_sub_cancel]

theorem translate_core (hx : x ∈ core S) (r : ℝ) : U.U r x ∈ core S := by
  obtain ⟨u, hu, y, rfl⟩ := hx
  rw [← S.commute _ hu.le]
  exact mem_core _ hu _

def evolved (U : OneParameterUnitaryGroup E) (A : ℝ → E → E) (x : E) (s : ℝ) :=
  U.U s (A s (U.U (-s) x))

def smear (U : OneParameterUnitaryGroup E) (A : ℝ → E → E) (x : E) :=
  ∫ s : ℝ, evolved U A x s

theorem evolved_heat (S : Heat U) (A : ℝ → E → E) (ht : 0 < t) (x : E) :
    evolved U A (S.T t x) = heatedSlice U S A t x := by
  funext s
  rw [evolved, heatedSlice, S.commute _ ht.le]

structure Slice (hU : PositiveSpectrum U) (A : ℝ → E → E) where
  exponent : ℝ
  constant : ℝ
  radius : ℝ
  subcritical : exponent < 1
  nonneg : 0 ≤ constant
  symmetric : ∀ s : ℝ, Symmetric (groupHeat hU) (A s)
  bound : ∀ s : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
    ‖A s ((groupHeat hU).T t x)‖ ≤ constant * t^(-exponent) * ‖x‖
  support : ∀ s : ℝ, radius < |s| → ∀ x ∈ core (groupHeat hU), A s x = 0
  continuous : ∀ x ∈ core (groupHeat hU), Continuous fun s => A s x

namespace Slice

variable (F : Slice hU A)

def field (F : Slice hU A) (s : ℝ) : Seed hU (A s) :=
  ⟨F.exponent, F.constant, F.subcritical, F.nonneg, F.symmetric s, F.bound s⟩

include F in
theorem continuous_heated (ht : t ∈ Ioc (0 : ℝ) 1) (x : E) :
    Continuous (heatedSlice U (groupHeat hU) A t x) := by
  let T := (groupHeat hU).T t
  let y (s : ℝ) := U.U (-s) x
  have hy : Continuous y := (U.continuous x).comp continuous_neg
  have hw : Continuous (fun s => A s (T (y s))) := by
    apply continuous_iff_continuousAt.mpr
    intro s
    have hz := (F.continuous _ (mem_core _ ht.1 (y s))).tendsto s
    have hv : Tendsto (fun r => A r (T (y r - y s))) (𝓝 s) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hb := ((hy.tendsto s).sub_const (y s)).norm.const_mul (F.constant * t^(-F.exponent))
      rw [sub_self, norm_zero, mul_zero] at hb
      exact squeeze_zero (fun _ => norm_nonneg _) (fun r => F.bound r t ht _) hb
    have he := hv.add hz
    rw [zero_add] at he
    refine he.congr (fun r => ?_)
    change (F.field r).linear ht.1 (y r - y s) + (F.field r).linear ht.1 (y s) =
      (F.field r).linear ht.1 (y r)
    rw [map_sub, sub_add_cancel]
  exact (orbit_joint U).comp (continuous_id.prodMk hw)

def envelope (F : Slice hU A) : ℝ → ℝ :=
  (Icc (-F.radius) F.radius).indicator (fun _ => F.constant)

theorem estimate (F : Slice hU A) : SliceEstimate (groupHeat hU) A F.exponent F.envelope where
  integrable := (integrable_indicator_iff measurableSet_Icc).mpr
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne))
  nonneg _ := indicator_nonneg (fun _ _ => F.nonneg) _
  measurable _ ht x := (F.continuous_heated ht x).aestronglyMeasurable
  sub s _ ht x y := ((F.field s).linear ht.1).map_sub x y
  bound s t ht x := by
    by_cases hs : |s| ≤ F.radius
    · rw [envelope, indicator_of_mem (show s ∈ Icc _ _ from abs_le.mp hs)]
      exact F.bound s t ht x
    · have hh : s ∉ Icc (-F.radius) F.radius := fun h => hs (abs_le.mpr h)
      rw [envelope, indicator_of_notMem hh, F.support s (not_le.mp hs) _ (mem_core _ ht.1 x),
        norm_zero, zero_mul, zero_mul]

include F in
theorem integrable (hx : x ∈ core (groupHeat hU)) : Integrable (evolved U A x) := by
  obtain ⟨u, hu, y, rfl⟩ := small_time hx
  rw [evolved_heat _ _ hu.1]
  exact F.estimate.integrable_slice hu y

end Slice
end UniqueCFT.Diamond.Domain.Magnetic
end
