module

public import UniqueCFT.Selection.PotentialSectorSum
public import UniqueCFT.Selection.PotentialDiscrepancy
public import UniqueCFT.Entropy.Loop.ForceStraight
public import UniqueCFT.Entropy.Inner.Parameter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The finite-arm sector error is a measured pressure difference.
The unbounded typical arm length only enters inside the pressure,
so the raw estimate on each angular slice is independent of it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real Filter

variable {S : Finset Site → ℝ} {M β r T b : ℝ} {L : ℝ → ℝ}

def shell (S : Finset Site → ℝ) (L : ℝ → ℝ) (β r b θ : ℝ) :=
  θ * max 0 (r^2 * isolated S r (β/2) θ -
    r^2 * Inner.capDrop S r (L b) (θ - Sector.shift b))

def shellLog (S : Finset Site → ℝ) (L : ℝ → ℝ) (β b t : ℝ) :=
  ∫ θ in Sector.core (β/4) b, shell S L β (exp t) b θ

variable {X : Type*} [MeasurableSpace X] {s φ u : X → ℝ}

theorem measurable_isolated (h : StripEntropy S M) (hs : Measurable s)
    (β : ℝ) (hφ : Measurable φ) :
    Measurable (fun x => isolated S (s x) β (φ x)) := by
  have hr : Measurable (fun x => rise (s x) (φ x)) :=
    hs.mul (measurable_const.sub (measurable_cos.comp hφ))
  exact ((rootMean_antitone h.submod h.site).measurable.comp hs).sub
    (TwoSided.measurable_pressure S (measurable_left hs measurable_const)
      (measurable_point hs measurable_const hr).neg)

theorem measurable_shell (h : StripEntropy S M) (hL : Measurable L)
    (β : ℝ) (hs : Measurable s) (hu : Measurable u) (hφ : Measurable φ) :
    Measurable (fun x => shell S L β (s x) (u x) (φ x)) := by
  have hd := hφ.sub (Sector.shift_measurable.comp hu)
  have ht := Inner.measurable_capPoint hs ((hL.comp hu).mul hs) hd
  have hc := ((rootMean_antitone h.submod h.site).measurable.comp hs).sub
    (Inner.measurable_frontDensity_params S hs ht)
  exact hφ.mul (measurable_const.max (((hs.pow_const 2).mul
    (measurable_isolated h hs (β/2) hφ)).sub ((hs.pow_const 2).mul hc)))

theorem shellLog_measurable (h : StripEntropy S M) (hL : Measurable L) (β : ℝ) :
    Measurable (Function.uncurry (shellLog S L β)) := by
  let B : Set ((ℝ × ℝ) × ℝ) := {z | z.2 ∈ Sector.core (β/4) z.1.1}
  have hm : MeasurableSet B := (measurableSet_lt measurable_fst.fst measurable_snd).inter
    (measurableSet_le measurable_snd ((measurable_const.mul measurable_fst.fst).min
      measurable_const))
  have hu := (measurable_shell h hL β (measurable_exp.comp measurable_fst.snd)
    measurable_fst.fst measurable_snd).indicator hm
  have hx (z : ℝ × ℝ) :
      (fun θ => B.indicator (fun p => shell S L β (exp p.1.2) p.1.1 p.2) (z,θ)) =
        (Sector.core (β/4) z.1).indicator (shell S L β (exp z.2) z.1) := by
    ext θ
    simp only [B, indicator, mem_ofPred_eq]
  have he : Function.uncurry (shellLog S L β) =
      fun z : ℝ × ℝ => ∫ θ, B.indicator (fun p => shell S L β (exp p.1.2) p.1.1 p.2) (z,θ) := by
    ext z
    rw [hx z, Sector.core, integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  have hw : StronglyMeasurable (Function.uncurry (fun (z : ℝ × ℝ) θ =>
      B.indicator (fun p => shell S L β (exp p.1.2) p.1.1 p.2) (z,θ))) := hu.stronglyMeasurable
  exact hw.integral_prod_right.measurable

theorem shell_nonneg (S : Finset Site → ℝ) (L : ℝ → ℝ) (β r b : ℝ)
    {θ : ℝ} (hθ : 0 ≤ θ) : 0 ≤ shell S L β r b θ :=
  mul_nonneg hθ (le_max_left _ _)

theorem shellLog_nonneg (S : Finset Site → ℝ) (L : ℝ → ℝ) (β : ℝ)
    (hb : 0 < b) (t : ℝ) : 0 ≤ shellLog S L β b t := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  exact shell_nonneg _ _ _ _ _ (hb.trans hθ.1).le

theorem shell_integrable (h : StripEntropy S M) (hL : Measurable L)
    (β r : ℝ) (hb : 0 < b) (hT : 0 ≤ T) :
    IntegrableOn (shell S L β r b) (Sector.core T b) := by
  unfold Sector.core
  have hm : Measurable (shell S L β r b) :=
    measurable_shell h hL β measurable_const measurable_const measurable_id
  have hM := (abs_nonneg _).trans (h.site 0 ∅)
  refine Integrable.of_bound hm.aestronglyMeasurable (T * (r^2 * (M+M))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hp := hb.trans hθ.1
  rw [Real.norm_of_nonneg (shell_nonneg _ _ _ _ _ hp.le),shell,← mul_sub,
    isolated,Inner.capDrop,sub_sub_sub_cancel_left]
  refine mul_le_mul (le_min_iff.mp hθ.2).2 (max_le (by positivity) ?_)
    (le_max_left _ _) hT
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((abs_sub _ _).trans
    (add_le_add (Inner.frontDensity_abs_le h.site _ _) (TwoSided.pressure_bound h.site _ _))))
    (sq_nonneg r)

end UniqueCFT.Selection.WingMotion
end
