module

public import UniqueCFT.Entropy.Repair.Isolated
public import UniqueCFT.Selection.Loop.Balance
public import UniqueCFT.Selection.Loop.Work

/-! Measurability of the two angular errors when the physical radius
and the opening both vary. The angular cutoff is placed inside each
integrand before applying parameter integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real Geometry Entropy Entropy.Sweep Entropy.Sweep.Shoulder

variable {Ω : Type*} [MeasurableSpace Ω] {S : Finset Site → ℝ} {M : ℝ}
    {r β : Ω → ℝ}

theorem measurable_soloError (h : StripEntropy S M)
    (hr : Measurable r) (hb : Measurable β) :
    Measurable (fun x => soloError S (r x) (β x)) := by
  let A := {p : Ω × ℝ | 0 < p.2 ∧ p.2 ≤ β p.1 / 2}
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd ((hb.comp measurable_fst).div_const 2))
  have hs : Measurable (fun p : Ω × ℝ => r p.1) := hr.comp measurable_fst
  have hβ : Measurable (fun p : Ω × ℝ => β p.1) := hb.comp measurable_fst
  have hy : Measurable (fun p : Ω × ℝ => rise (r p.1) p.2) :=
    hs.mul (measurable_const.sub (measurable_cos.comp measurable_snd))
  have hd : Measurable (fun p : Ω × ℝ => isolated S (r p.1) (β p.1) p.2) :=
    ((rootMean_antitone h.submod h.site).measurable.comp hs).sub
      (TwoSided.measurable_pressure S (measurable_left hs hβ) (measurable_point hs hβ hy).neg)
  let F := fun p : Ω × ℝ => sin p.2 * ((r p.1)^2 * isolated S (r p.1) (β p.1) p.2) -
    Inner.fullCharge S (r p.1) p.2
  have hm : Measurable F :=
    ((measurable_sin.comp measurable_snd).mul ((hs.pow_const (2:ℕ)).mul hd)).sub
      (Inner.measurable_fullCharge_params h hs measurable_snd)
  have he (x) : soloError S (r x) (β x) = ∫ θ, A.indicator F (x,θ) := by
    rw [soloError, ← integral_indicator measurableSet_Ioc]
    rfl
  simp_rw [he]
  have ht : Measurable (Function.uncurry (fun x θ => A.indicator F (x,θ))) := hm.indicator ha
  exact ht.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_sweepError (h : StripEntropy S M)
    (hr : Measurable r) (hb : Measurable β) :
    Measurable (fun x => sweepError S (r x) (β x)) := by
  let A := {p : Ω × ℝ | β p.1 / 2 < p.2 ∧ p.2 < π / 2}
  have ha : MeasurableSet A := (measurableSet_lt
    ((hb.comp measurable_fst).div_const 2) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  let F := fun p : Ω × ℝ => Inner.fullProfile S (r p.1) p.2
  have hm : Measurable F :=
    (Inner.measurable_fullCharge_params h (hr.comp measurable_fst) measurable_snd).const_mul 2
  have he (x) : sweepError S (r x) (β x) =
      (∫ θ, A.indicator F (x,θ)) - pairLog S (log (r x)) := by
    rw [sweepError, ← integral_indicator measurableSet_Ioo]
    rfl
  simp_rw [he]
  have ht : Measurable (Function.uncurry (fun x θ => A.indicator F (x,θ))) := hm.indicator ha
  exact ht.stronglyMeasurable.integral_prod_right.measurable.sub
    ((pair_continuous h).measurable.comp (measurable_log.comp hr))

end UniqueCFT.Selection.Loop
end
