module

public import UniqueCFT.Entropy.Repair.Sample
public import UniqueCFT.Geometry.ArcRegion

/-! Joint parameter measurability without selecting a measurable
Lipschitz extension. The actual body of the selected chart has a
closed-projection description involving only the physical arcs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

theorem measurable_pressure_family (S : Finset Site → ℝ) {A : X → Set ℂ}
    (ha : ∀ x, Window (A x)) (hm : MeasurableSet {p : X × ℂ | p.2 ∈ A p.1})
    {z : X → ℂ} (hz : Measurable z) :
    Measurable (fun x => pressure S (A x) (z x)) := by
  have he : Measurable (fun p : X × Circle => environment (A p.1) p.2 (z p.1)) := by
    apply measurable_finset_iff.mpr
    intro i
    by_cases hi : i = 0
    · simp only [mem_env (ha _), hi, ne_eq, not_true_eq_false, false_and]
      exact measurable_const
    have hu : Measurable (fun p : X × Circle => (p.1, z p.1 + rotation p.2 (embed i))) :=
      measurable_fst.prodMk ((hz.comp measurable_fst).add
        ((Circle.measurable_coe.comp measurable_snd).mul_const _))
    simp only [mem_env (ha _), ne_eq, hi, not_false_eq_true, true_and]
    exact measurableSet_setOfPred.mp (hu hm)
  have hh : Measurable (Function.uncurry (fun x a => score S (A x) a (z x))) :=
    (measurable_of_countable (increment S 0)).comp he
  exact hh.stronglyMeasurable.integral_prod_right.measurable

variable {R r : X → ℝ} {a : ℝ}

theorem measurable_body (hR : Measurable R) (hr : Measurable r)
    (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (ha : Tiny a) :
    MeasurableSet {p : X × ℂ | p.2 ∈ (chart (h₁ p.1) (h₂ p.1) ha).body} := by
  have he (x : X) : (chart (h₁ x) (h₂ x) ha).body = region (R x) (r x) a :=
    (patch_chart _ _ _).body_eq
  simp_rw [he]
  exact (((hR.prodMk hr).comp measurable_fst).prodMk measurable_snd) (measurable_region a)

theorem measurable_scaledPressure (S : Finset Site → ℝ) {N : X → ℝ}
    (hN : Measurable N) (hR : Measurable R) (hr : Measurable r)
    (h₁ : ∀ x, 0 < R x) (h₂ : ∀ x, 0 < r x) (ha : Tiny a) :
    Measurable (fun p : X × Plane =>
      scaledPressure S (chart (h₁ p.1) (h₂ p.1) ha) (N p.1) p.2) := by
  have hm := measurable_body (hR.comp (@measurable_fst X Plane _ _))
    (hr.comp measurable_fst) (fun p => h₁ p.1) (fun p => h₂ p.1) ha
  have hz : Measurable (fun p : X × Plane => asComplex (N p.1 • p.2)) :=
    continuous_asComplex.measurable.comp ((hN.comp measurable_fst).smul measurable_snd)
  exact ((hN.comp measurable_fst).pow_const (2 : ℕ)).mul
    (measurable_pressure_family S (fun _ => window_body _) hm hz)

end UniqueCFT.Entropy.Repair
end
