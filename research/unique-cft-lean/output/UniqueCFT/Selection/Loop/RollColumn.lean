module

public import UniqueCFT.Selection.Loop.RollLaw
public import UniqueCFT.Selection.Loop.Column
public import UniqueCFT.Entropy.Roll.Physical
public import UniqueCFT.Geometry.LoopRoll

/-! Express the measured loop column as the physical pair integral.
In particular the log-time offset multiplies the mesh, so it does not
enter the geometry of the two cap trajectories. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter Geometry Entropy Entropy.Sweep
open scoped ENNReal

namespace Loop

variable {S : Finset Site → ℝ} {M : ℝ}

def arcValue (S : Finset Site → ℝ) (t β : ℝ) (a : RollPoint) :=
  Roll.interior S (exp (t+a.1.1)) a.2.2 ((a.2.1-a.2.2)/2) a.1.2 β

def arcEdge (S : Finset Site → ℝ) (t β : ℝ) (a : RollPoint) :=
  16*((a.2.1+a.2.2)/2)*arcValue S t β a

theorem arcValue_measurable (h : StripEntropy S M) (t β : ℝ) :
    Measurable (arcValue S t β) := by
  unfold arcValue
  apply Roll.interior_measurable h <;> fun_prop

theorem arcEdge_measurable (h : StripEntropy S M) (t β : ℝ) :
    Measurable (arcEdge S t β) := by
  unfold arcEdge
  exact Measurable.mul (by fun_prop) (arcValue_measurable h t β)

theorem arcValue_bounded (h : SiteBound S M) (t β : ℝ) :
    ∃ B > (0:ℝ), ∀ a : RollPoint, a.1.1 ∈ Icc (-1:ℝ) 1 →
      (a.2.1-a.2.2)/2 ∈ Icc (3/4) (5/4) → |arcValue S t β a| ≤ B := by
  let F (p : ℝ × ℝ) := |exp (t+p.1)^2*p.2| * (M+M) * volume.real (Ioc (β/2) (π-β/2))
  have hc : Continuous F := by unfold F; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (-1:ℝ) 1 ×ˢ Icc (3/4:ℝ) (5/4))).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro a hv hr
  have hb := hB (a.1.1,(a.2.1-a.2.2)/2) ⟨hv,hr⟩
  exact (Roll.interior_bound h _ _ _ _ _).trans
    ((le_abs_self _).trans (hb.trans (le_max_left _ _)))

theorem scaled_interior (S : Finset Site → ℝ) (t v R r ψ β : ℝ) :
    exp v * Roll.interior S (exp t) (exp v * R) (exp v * r) ψ β =
      Roll.interior S (exp (t+v)) R r ψ β := by
  rw [Roll.interior, Roll.interior, ← integral_const_mul, exp_add]
  apply integral_congr_ae
  filter_upwards with φ
  rw [ArcLoop.capSample,ArcLoop.capSample, mul_assoc (exp t) (exp v) r, mul_assoc (exp t) (exp v) R]
  ring

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)
  {S : Finset Site → ℝ} {M β : ℝ}

theorem weighted_integrable (h : StripEntropy S M) (t β : ℝ) :
    Integrable (fun a => Q.weight a.2 * arcValue S t β a) Q.rollLaw := by
  have := Q.rollLaw_finite
  obtain ⟨B,_,hB⟩ := arcValue_bounded h.site t β
  obtain ⟨C,hC⟩ := contacts_compact.exists_bound_of_continuousOn Q.weight_smooth.continuous.continuousOn
  apply Integrable.of_bound ((Q.weight_smooth.continuous.measurable.comp measurable_snd).mul
    (arcValue_measurable h t β)).aestronglyMeasurable (C*B)
  filter_upwards [Q.rollLaw_ae] with a ha
  have hr := (contacts_radii ha.2).2
  rw [Pi.mul_apply,norm_mul]
  exact mul_le_mul (hC _ ha.2) (hB a ha.1.1 ⟨by linarith [hr.1],by linarith [hr.2]⟩)
    (norm_nonneg _) ((norm_nonneg _).trans (hC _ ha.2))

theorem density_eq_weight (S : Finset Site → ℝ) (t β : ℝ) (a : RollPoint) :
    (ENNReal.ofReal (Q.pairDensity a.2)).toReal • arcEdge S t β a =
      Q.weight a.2 * arcValue S t β a := by
  rw [ENNReal.toReal_ofReal (Q.pairDensity_nonneg _), smul_eq_mul, arcEdge, weight]
  ring

variable {Q}

theorem Centered.weighted (hQ : Q.Centered) (h : StripEntropy S M) (t β : ℝ) :
    (∫ z, (∫ ψ in phases, arcEdge S t β (rollPoint t (z,ψ)))
      ∂testedRadii P.a P.b Q.φ Q.χ t) =
      ∫ a, Q.weight a.2 * arcValue S t β a ∂Q.rollLaw := by
  have := phases_finite
  have := Q.physical.radii_probability t
  have hm := hQ.roll_map t
  have hd : Measurable (fun a : RollPoint => ENNReal.ofReal (Q.pairDensity a.2)) :=
    Q.pairDensity_smooth.continuous.measurable.ennreal_ofReal.comp measurable_snd
  have ht : ∀ᵐ a ∂Q.rollLaw, ENNReal.ofReal (Q.pairDensity a.2) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (arcEdge S t β)
      (Q.rollLaw.withDensity (fun a => ENNReal.ofReal (Q.pairDensity a.2))) := by
    rw [integrable_withDensity_iff_integrable_smul' hd ht]
    simp only [Q.density_eq_weight]
    exact Q.weighted_integrable h t β
  have he := integral_prod _ (hm.integrable_comp_of_integrable hi)
  simp only [Function.comp_apply] at he
  rw [← he, ← integral_map hm.measurable.aemeasurable (arcEdge_measurable h t β).aestronglyMeasurable,
    hm.map_eq, integral_withDensity_eq_integral_toReal_smul hd ht]
  simp only [Q.density_eq_weight]

theorem measured_edge (h : LoopData P S M) (t : ℝ) (hβ : β ≤ π) (z : Sample Ω)
    (hz : LoopRange ((logRadii z.1).1 - t, (logRadii z.1).2 - t)) :
    ((Q.column h t).s z).interior β =
      ∫ ψ in phases, arcEdge S t β (rollPoint t (z.1,ψ)) := by
  have hh : 3*angleWidth ≤ 4*angleWidth := by linarith [angleWidth_pos]
  rw [LoopSweep.interior,intervalIntegral.integral_of_le hh,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ψ
  have hg := ArcLoop.Gap.scaled (exp_pos t) (cap_pos t z) (cap_small t z)
  change 16 * ((innerRadius t z + capRadius t z) * ((ArcLoop.measureLoop h.entropy hg).cap ψ).interior β)
    = _
  rw [← Roll.interior_eq h.entropy hg _ hβ, cap_eq hz]
  let v := z.1.2 - t
  let x := exp z.1.1.1
  let y := exp z.1.1.2
  have hx : exp ((logRadii z.1).1 - t) = exp v * x := by
    change exp (z.1.2 + z.1.1.1 - t) = _
    rw [add_sub_right_comm,exp_add]
  have hy : innerRadius t z = exp v * y := by
    change exp (z.1.2 + z.1.1.2 - t) = _
    rw [add_sub_right_comm,exp_add]
  rw [hx,hy,show (exp v * x - exp v * y)/2 = exp v * ((x-y)/2) by ring]
  change _ = 16*((x+y)/2)*Roll.interior S (exp (t+v)) y ((x-y)/2) ψ β
  rw [← scaled_interior]
  ring

theorem Centered.column_interior (hQ : Q.Centered) (h : LoopData P S M) (t : ℝ)
    (hβ : β ≤ π) :
    (Q.column h t).interior β =
      ∫ a, Q.weight a.2 * arcValue S t β a ∂Q.rollLaw := by
  have := Q.probability
  have := Q.physical.radii_probability t
  rw [← hQ.weighted h.entropy, LoopColumn.interior]
  change (∫ z, ((Q.column h t).s z).interior β ∂(testedRadii P.a P.b Q.φ Q.χ t).prod Q.μ) = _
  have he := integral_fun_fst (μ := testedRadii P.a P.b Q.φ Q.χ t) (ν := Q.μ)
    (fun z => ∫ ψ in phases, arcEdge S t β (rollPoint t (z,ψ)))
  rw [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at he
  rw [← he]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hQ.localRadii t)] with z hz
  exact measured_edge h t hβ z hz

end AngularProbe
end UniqueCFT.Selection
end
