module

public import NonzeroQFT.HankelCluster
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
import NonzeroQFT.AngularDensityUniqueness

/-! Unit-mass Schwartz mollifiers and the positive-side room at finitely many centers. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory OsterwalderSchraderAxiom Filter Set
open scoped Topology

/-- A nonnegative one-point Schwartz smearing, of total mass one and supported within
a prescribed radius of its center. The profile inside the ball is unrestricted. -/
structure IsUnitBumpAt (f : RealTest) (x : Point 2) (r : ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ f y
  mass : (∫ y, f y) = 1
  support : Function.support (f : Point 2 → ℝ) ⊆ Metric.closedBall x r

theorem IsUnitBumpAt.mono {f : RealTest} {x : Point 2} {r s : ℝ}
    (h : IsUnitBumpAt f x r) (hrs : r ≤ s) : IsUnitBumpAt f x s :=
  ⟨h.nonneg, h.mass, h.support.trans (Metric.closedBall_subset_closedBall hrs)⟩

/-- A bump supported in a finite-radius ball has compact support. -/
theorem IsUnitBumpAt.hasCompactSupport {f : RealTest} {x : Point 2} {r : ℝ}
    (h : IsUnitBumpAt f x r) : HasCompactSupport (f : Point 2 → ℝ) :=
  (isCompact_closedBall x r).of_isClosed_subset isClosed_closure
    (closure_minimal h.support Metric.isClosed_closedBall)

/-- A concrete mollifier with support radius `r` at every positive scale. -/
def unitBumpTest (x : Point 2) (r : ℝ) (hr : 0 < r) : RealTest :=
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  b.hasCompactSupport_normed.toSchwartzMap (b.contDiff_normed (μ := volume))

theorem isUnitBumpAt_unitBumpTest (x : Point 2) (r : ℝ) (hr : 0 < r) :
    IsUnitBumpAt (unitBumpTest x r hr) x r := by
  let b : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b.nonneg_normed, b.integral_normed, ?_⟩
  change Function.support (b.normed volume) ⊆ _
  rw [b.support_normed_eq]
  exact Metric.ball_subset_closedBall

/-- A common ball radius preserves the half-space condition at finitely many positive centers. -/
theorem FieldMirror.exists_positive_center_radius (m : FieldMirror) {k : ℕ} (x : Fin k → Point 2)
    (hx : ∀ i, 0 < m.level (x i)) :
    ∃ r > (0 : ℝ), ∀ i y, y ∈ Metric.closedBall (x i) r → 0 < m.level y := by
  have hi (i : Fin k) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ∀ y ∈ Metric.closedBall (x i) r, 0 < m.level y := by
    obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const m.continuous_level).mem_nhds (hx i))
    filter_upwards [(eventually_lt_nhds hR).filter_mono (nhdsWithin_le_nhds :
        𝓝[>] (0 : ℝ) ≤ 𝓝 0)] with r hr
    exact fun _ hy => hsub ((Metric.closedBall_subset_ball hr) hy)
  obtain ⟨r,hr,h⟩ := (((eventually_all.mpr hi).and (self_mem_nhdsWithin (s := Ioi 0))).exists)
  exact ⟨r,h,hr⟩

/-- Finitely many distinct reflected and unreflected centers remain distinct after a
small common backward displacement of the positive cluster. Their positive-side
locations persist for the same displacement. -/
theorem FieldMirror.exists_separated_backshift (m : FieldMirror) {k : ℕ}
    (y : Fin k → Point 2) (v : Point 2) (hy : ∀ i, 0 < m.level (y i))
    (hsep : Function.Injective (Fin.append (fun i => m.reflect.symm (y i)) y)) :
    ∃ δ > (0 : ℝ),
      (∀ i, 0 < m.level (y i - δ • v)) ∧
      Function.Injective (Fin.append (fun i => m.reflect.symm (y i - δ • v)) (fun i => y i - δ • v)) := by
  let Y (t : ℝ) (i : Fin k) := y i - t • v
  let Z (t : ℝ) := Fin.append (fun i => m.reflect.symm (Y t i)) (Y t)
  have hY (i : Fin k) : Continuous fun t : ℝ => Y t i :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hZ : Continuous Z := by
    apply continuous_pi
    refine Fin.addCases (fun i => ?_) (fun j => ?_)
    · simpa only [Z, Fin.append_left, Function.comp_def] using m.reflect.symm.continuous.comp (hY i)
    · simpa only [Z, Fin.append_right] using hY j
  have hzero : Function.Injective (Z 0) := by simpa [Z,Y] using hsep
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (Z t) :=
    (hZ.tendsto 0).eventually ((isOpen_setOf_injective_config 2 _).mem_nhds hzero)
  have hpos (i : Fin k) : ∀ᶠ t : ℝ in 𝓝 0, 0 < m.level (Y t i) :=
    ((m.continuous_level.comp (hY i)).tendsto 0).eventually_const_lt (by simpa [Y] using hy i)
  have he := ((eventually_all.mpr hpos).and hnear).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, h⟩ := (htpos.and he).exists
  exact ⟨t, ht, h⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
