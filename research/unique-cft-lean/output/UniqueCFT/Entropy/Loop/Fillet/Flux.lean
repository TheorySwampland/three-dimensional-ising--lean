module

public import UniqueCFT.Entropy.Loop.Fillet.FluxBound

/-! The full angle and radius sweeps have finite absolute work on
the product of the parameter interval with the infinite half-line. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Real MeasureTheory Set

variable {S : Finset Site → ℝ} {s u β v M η C : ℝ}
    (h : StripEntropy S M) (hi : UnitForce S η) (hg : Balance S η)
    (hf : ForceControl (force S) η C)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hη : η ≤ 1/2)

include h hi hg hf hs hu hb hη

theorem flux_integrable_b :
    Integrable (Function.uncurry (flux S (fun t => height s u t) (fun t => velB s u t)))
      ((volume.restrict (Ioc 0 β)).prod (volume.restrict (Iio 0))) := by
  refine integrable_flux_of_uniform
    (B := (s+u)*(|stripCeiling S| + C*(1 + log (2 + s + u))^2 / u))
    (measurable_height_flux S (r := fun _ => s) (d := fun _ => u) (b := id)
      measurable_const measurable_const measurable_id
      (measurable_velB measurable_const measurable_const measurable_fst measurable_snd)) ?_
  intro t ht
  have ht' : t ∈ Ioc 0 η := ⟨ht.1,ht.2.trans hb.2⟩
  have ht'' : t ∈ Ioc 0 (1/2:ℝ) := ⟨ht.1,ht'.2.trans hη⟩
  have hj := (hi.joint h hg hs hu ht').1
  exact ⟨(integral_velB S hs hu ht'' hj).1,(integral_abs_velB S hs hu ht'' hj).trans_le
    (mul_le_mul_of_nonneg_left (hi.joint_bound h hg hf hs hu ht' le_rfl) (add_pos hs hu).le)⟩

theorem flux_integrable_s (_hv : s ≤ v) :
    Integrable (Function.uncurry (flux S (fun t => height t u β) (fun t => velS t u β)))
      ((volume.restrict (Ioc s v)).prod (volume.restrict (Iio 0))) := by
  refine integrable_flux_of_uniform
    (B := tan (β/2)*(|stripCeiling S| + C*(1 + log (2 + v + u))^2 / u))
    (measurable_height_flux S (r := id) (d := fun _ => u) (b := fun _ => β)
      measurable_id measurable_const measurable_const
      (measurable_velS measurable_fst measurable_const measurable_const measurable_snd)) ?_
  intro t ht
  have ht' : 0 < t := hs.trans ht.1
  have hb' : β ∈ Ioc 0 (1/2:ℝ) := ⟨hb.1,hb.2.trans hη⟩
  have hj := (hi.joint h hg ht' hu hb).1
  exact ⟨(integral_velS S ht' hu hb' hj).1,(integral_abs_velS_le S ht' hu hb' hj).trans
    (mul_le_mul_of_nonneg_left (hi.joint_bound h hg hf ht' hu hb ht.2) (tan_half_pos hb').le)⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
