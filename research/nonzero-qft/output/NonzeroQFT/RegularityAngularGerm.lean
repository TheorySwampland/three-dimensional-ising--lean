module

public import NonzeroQFT.RegularitySeparated
public import NonzeroQFT.RegularityRealGerm
public import NonzeroQFT.RegularityRealPeriodDisk
public import NonzeroQFT.RegularityAngularBand
public import NonzeroQFT.RegularityAngular
import NonzeroQFT.CurrentStep
import NonzeroQFT.WickGrowth
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Real angular orbits of the separated canonical density. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter Function Set MeasureTheory OsterwalderSchraderAxiom
open scoped Topology

/-- The simultaneous plane rotation is analytic as a function of its real angle. -/
theorem analyticAt_planeConfigRotation {n : ℕ} (i j : Fin 3) (hij : i ≠ j)
    (x : Config 2 n) (t : ℝ) : AnalyticAt ℝ (fun s => planeConfigRotation i j hij s x) t := by
  apply AnalyticAt.pi
  intro a
  apply AnalyticAt.pi
  intro k
  change AnalyticAt ℝ (fun s => (coordinatePlaneRotation i j (Real.cos s) (Real.sin s)).mulVec (x a) k) t
  by_cases hki : k = i
  · subst k
    simp_rw [coordinatePlaneRotation_mulVec_left hij]
    exact (Real.analyticAt_cos.mul analyticAt_const).sub (Real.analyticAt_sin.mul analyticAt_const)
  by_cases hkj : k = j
  · subst k
    simp_rw [coordinatePlaneRotation_mulVec_right hij]
    exact (Real.analyticAt_sin.mul analyticAt_const).add (Real.analyticAt_cos.mul analyticAt_const)
  simp_rw [coordinatePlaneRotation_mulVec_other hki hkj]
  exact analyticAt_const

/-- For distinct insertion points the physical angular orbit is real analytic at
every real angle, including angles with repeated projections onto an axis. -/
theorem IsProbeTangent.analyticAt_mollifiedDensity_angular {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {n : ℕ} (i j : Fin 3) (hij : i ≠ j) {x : Config 2 n} (hx : Injective x) (t : ℝ) :
    AnalyticAt ℝ (fun s => mollifiedDensity μ n (planeConfigRotation i j hij s x)) t := by
  have hsep : Injective (planeConfigRotation i j hij t x) :=
    (rotationPointEquiv _ (planeRotation_orthogonal hij t)).injective.comp hx
  exact AnalyticAt.comp (f := fun s => planeConfigRotation i j hij s x)
    (ht.analyticAt_tendsto_mollifiedDensity_of_injective hsep).1 (analyticAt_planeConfigRotation i j hij x t)

/-- At every real center the angular orbit has a holomorphic germ with the
physical density as its real trace. -/
theorem IsProbeTangent.exists_mollifiedDensity_angular_germ {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {n : ℕ} (i j : Fin 3) (hij : i ≠ j) {x : Config 2 n} (hx : Injective x) (t : ℝ) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G t ∧ ∀ᶠ s : ℝ in 𝓝 t,
      G s = (mollifiedDensity μ n (planeConfigRotation i j hij s x) : ℂ) :=
  exists_complex_extension_of_real_analyticAt (ht.analyticAt_mollifiedDensity_angular i j hij hx t)

/-- The native quarter turn is an exact period of the angular density trace
at every separated configuration and every arity. -/
theorem IsProbeTangent.periodic_mollifiedDensity_angular {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {n : ℕ} (i j : Fin 3) (hij : i ≠ j) {x : Config 2 n} (hx : Injective x) :
    Periodic (fun s => mollifiedDensity μ n (planeConfigRotation i j hij s x)) (Real.pi / 2) := by
  have hp (j : ℕ) : 0 < N j := Nat.cast_pos.mp (inv_pos.mp (ht.1.1 j))
  have hw := (hasFreeBoxWickBound criticalBeta_nonneg).weightedCorrelationGrowth ν N hp
  obtain ⟨l, hl, hle, M, hc⟩ := exists_ultrafilter_cutoffJointConvergence ht.1.1 hw
  let : l.NeBot := hl
  have hconv : CutoffJointConvergenceAlong ν.val selectionProbe (inverseScale N) M l := hc
  have hd := hconv.hasMeasurableSeparatedDensity_orderedMollifiedDensity hle ht
  let R := planeConfigRotation (n := n) i j hij (Real.pi/2)
  have hq : (mollifiedDensity μ n ∘ R) =ᵐ[volume] mollifiedDensity μ n := by
    have heq := orderedMollifiedDensity_ae_eq μ n
    filter_upwards [heq, (measurePreserving_planeConfigRotation i j hij (Real.pi/2)).quasiMeasurePreserving.ae heq,
      hd.ae_quarterTurn hconv ht.1.1 n i j hij] with y h₁ h₂ h₃ using h₂.symm.trans (h₃.trans h₁)
  have hcont : ContinuousOn (mollifiedDensity μ n) {y | Injective y} :=
    fun y hy => (ht.analyticAt_tendsto_mollifiedDensity_of_injective hy).1.continuousAt.continuousWithinAt
  have hpoint := eqOn_injective_config_of_ae_eq (f := mollifiedDensity μ n ∘ R)
    (hcont.comp R.continuous.continuousOn (fun y hy =>
      (rotationPointEquiv _ (planeRotation_orthogonal hij _)).injective.comp hy)) hcont (ae_restrict_of_ae hq)
  intro t
  change mollifiedDensity μ n (planeConfigRotation i j hij (t + Real.pi/2) x) = _
  rw [add_comm t, planeConfigRotation_add]
  exact hpoint ((rotationPointEquiv _ (planeRotation_orthogonal hij t)).injective.comp hx)

/-- The real angular orbit extends to a single bounded holomorphic horizontal
strip of positive width. Both the width and the bound may depend on the
configuration. The extension has the native quarter-turn period. -/
theorem IsProbeTangent.exists_mollifiedDensity_angular_band {ν : CriticalState}
    {N : ℕ → ℕ} {μ : FieldLaw} (ht : IsProbeTangent ν selectionProbe (inverseScale N) μ)
    {n : ℕ} (i j : Fin 3) (hij : i ≠ j) {x : Config 2 n} (hx : Injective x) :
    ∃ r > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {z | |z.im| < r} ∧ (∀ z : ℂ, |z.im| < r → ‖G z‖ ≤ B) ∧
      (∀ t : ℝ, G t = (mollifiedDensity μ n (planeConfigRotation i j hij t x) : ℂ)) ∧
      Periodic G ((Real.pi / 2 : ℝ) : ℂ) := by
  have hp := (ht.periodic_mollifiedDensity_angular i j hij hx).comp Complex.ofReal
  obtain ⟨r, hr, B, hB, H⟩ := exists_uniform_disks_of_periodic_germs (by positivity) hp
    (ht.exists_mollifiedDensity_angular_germ i j hij hx)
  exact ⟨r, hr, B, hB, exists_periodic_horizontal_strip_of_disks hp hr H⟩

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
