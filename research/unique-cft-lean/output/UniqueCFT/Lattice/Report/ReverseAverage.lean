module

public import UniqueCFT.Lattice.Report.ReverseContract

/-! Finite reverse disintegration for every legal step. The forward
law is the actual coarse instrument and the reverse kernel uses the
letters of its immediate predecessor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open QFTModel.Ising3D MeasureTheory Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {W : Allowed P s} {V : Allowed P (s*n)} {hn : 0 < n} {t : ℝ}

theorem Instrument.table_average {A I : Type} [d : DecidableEq I] [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (K : I → Instrument A)
    (μ : ProbabilityMeasure SpinConfiguration)
    (O : Finset I) (f : (↥O → A) → ℝ) :
    (∫ x, f (O.restrict x) ∂Instrument.table K μ) =
      ((Instrument.array fun i : ↥O => K i.val).law μ).mean f := by
  have hd : d = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  subst d
  rw [← integral_map (Finset.measurable_restrict O).aemeasurable
    (measurable_of_finite f).aestronglyMeasurable, table_restrict, Law.integral_eq_mean]

namespace Allowed

variable (W : Allowed P s) (a : P.menu.A)

theorem average [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (O : Finset Site) (f : (↥O → P.menu.A) → ℝ) :
    (∫ x, f (O.restrict x) ∂Instrument.table W.copies ν.val) = ((W.array O).law ν.val).mean f := by
  exact Instrument.table_average W.copies ν.val O f

theorem back_local (hn : 0 < n) (t : ℝ) (i : P.menu.I) (O : Finset Site)
    (f : (Site → P.menu.A) → ℝ) : Reads O (fun x => W.back hn t i a O x f) := by
  intro x y h
  have he : O.restrict x = O.restrict y := funext fun j => h j.val j.property
  unfold back
  dsimp only
  rw [← BlockRule.report_posterior, ← BlockRule.report_posterior, he]

namespace Follows

variable {W} (h : W.Follows V hn t)

include h in
theorem law_report (O : Finset Site) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let J := T.inputs O
    (V.array O).law ν.val =
      ((W.array J).law ν.val).bind ((T.compile J a).report O) := by
  intro T J
  have hg : T.Realizes W.copies V.copies := h
  ext z
  let y := Update.fill O a z
  have he : O.restrict y = z := funext fun j => by simp [y,Update.fill,j.property]
  rw [← he, Law.bind_mass]
  simp_rw [BlockRule.report_mass]
  exact (Instrument.likelihood_integral V.copies ν.val O y).symm.trans
    (hg.probability ν.val a y (Finset.Subset.refl _))

include h in
theorem back_pair [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (O : Finset Site) (f : (Site → P.menu.A) → ℝ) (g : (↥O → P.menu.A) → ℝ) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let J := T.inputs O
    (∫ y, g (O.restrict y) * W.back hn t V.slot a O y f ∂Instrument.table V.copies ν.val) =
      ((W.array J).law ν.val).mean (fun x =>
        f (Update.fill J a x) * (((T.compile J a).report O) x).mean g) := by
  intro T J
  let q := (W.array J).law ν.val
  let R := (T.compile J a).report O
  let u := fun z => f (Update.fill J a z)
  let F := fun z => g z * (q.posterior R z).mean u
  have he (y) : g (O.restrict y) * W.back hn t V.slot a O y f = F (O.restrict y) := by
    unfold F R
    rw [BlockRule.report_posterior]
    rfl
  simp_rw [he]
  rw [V.average O F, h.law_report a O]
  exact q.disintegrate R u g

include h in
theorem back_average [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (O : Finset Site) (f : (Site → P.menu.A) → ℝ) :
    let T := (P.menu.rule V.slot).update hn t P.menu.mark
    let J := T.inputs O
    (∫ y, W.back hn t V.slot a O y f ∂Instrument.table V.copies ν.val) =
      ∫ x, f (Update.fill J a (J.restrict x)) ∂Instrument.table W.copies ν.val := by
  intro T J
  rw [W.average J (fun z => f (Update.fill J a z))]
  simpa only [one_mul, Law.mean_const, mul_one] using h.back_pair a O f (fun _ => 1)

end Follows
end Allowed
end UniqueCFT.Report
end
