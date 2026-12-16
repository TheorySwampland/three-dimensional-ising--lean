module

public import UniqueCFT.Selection.Loop.RollReading
public import UniqueCFT.Entropy.Roll.FrontGraph
public import UniqueCFT.Entropy.Roll.ReadingBox

/-! Measurability and integrability of the unaveraged charges on the
common law. This finite-mesh assertion makes no uniform-in-time claim. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open scoped Classical
open Set Metric MeasureTheory Real Geometry.Roll Entropy Entropy.Sweep Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)
  {x k κ : ℝ}

private def fixedPair (a : RollPoint) : ℝ × ℝ :=
  if a.2 ∈ contacts then a.2 else (3,1)

private theorem fixedPair_mem (a : RollPoint) : fixedPair a ∈ contacts := by
  unfold fixedPair
  split
  · assumption
  · exact ⟨⟨by norm_num,by norm_num⟩,by norm_num,by norm_num⟩

private theorem fixedPair_measurable : Measurable fixedPair :=
  Measurable.ite (measurable_snd (show MeasurableSet contacts from measurableSet_Icc))
    measurable_snd measurable_const

private theorem reading_measurable (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : k ≤ 1) (hκ : 0 ≤ κ) :
    AEMeasurable (Q.frontRead S t x k h) Q.rollLaw ∧
    AEMeasurable (Q.linearRead S t x κ h) Q.rollLaw := by
  let r (a : RollPoint) := ((fixedPair a).1-(fixedPair a).2)/2
  let d (a : RollPoint) := ((fixedPair a).2+r a)/r a
  let b (a : RollPoint) := h*Q.weight (fixedPair a)/r a
  let N (a : RollPoint) := exp (t+a.1.1)*r a
  have hr : Measurable r := (fixedPair_measurable.fst.sub fixedPair_measurable.snd).div_const 2
  have hd : Measurable d := (fixedPair_measurable.snd.add hr).div hr
  have hb : Measurable b :=
    (measurable_const.mul (Q.weight_smooth.continuous.measurable.comp fixedPair_measurable)).div hr
  have hm : Measurable N := by unfold N; fun_prop
  have hn (a : RollPoint) : 0 < N a :=
    mul_pos (exp_pos _) (lt_of_lt_of_le (by norm_num : (0:ℝ)<7/8)
      (contacts_radii (fixedPair_mem a)).2.1)
  have hg (a : RollPoint) : d a ∈ Icc (3/2) 3 :=
    Roll.orbit_ratio (contacts_radii (fixedPair_mem a)).1 (contacts_radii (fixedPair_mem a)).2
  have hs := Roll.Parametric.const (X := RollPoint) (window_ball 0 1)
  have he := Roll.Parametric.transformed_rear hd measurable_fst.snd hg hx
  have hv := Roll.Parametric.transformed_rear hd measurable_fst.snd hg
    (show |-x| ≤ 1/32 by rwa [abs_neg])
  have hf := Roll.Parametric.circular hd hb (fun a => by linarith only [(hg a).1]) hk
  have hl := Roll.Parametric.straight hb hκ
  constructor
  · apply (Roll.Parametric.reading S hs hf hv hm hn).aemeasurable.congr
    filter_upwards [Q.rollLaw_ae] with a ha
    simp only [frontRead,N,d,b,r,fixedPair,ite_eq_left ha.2]
  · apply (Roll.Parametric.reading S hs hl he hm hn).aemeasurable.congr
    filter_upwards [Q.rollLaw_ae] with a ha
    simp only [linearRead,N,d,b,r,fixedPair,ite_eq_left ha.2]

theorem frontRead_aemeasurable (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : k ≤ 1) :
    AEMeasurable (Q.frontRead S t x k h) Q.rollLaw :=
  (Q.reading_measurable S t h hx hk (κ := 0) le_rfl).1

theorem linearRead_aemeasurable (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : 0 ≤ κ) :
    AEMeasurable (Q.linearRead S t x κ h) Q.rollLaw :=
  (Q.reading_measurable S t h hx (k := 1) le_rfl hk).2

private theorem reading_bound (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : k ≤ 1) (hκ : 0 ≤ κ) :
    ∃ B : ℝ, ∀ᵐ a ∂Q.rollLaw, |Q.frontRead S t x k h a| ≤ B ∧ |Q.linearRead S t x κ h a| ≤ B := by
  obtain ⟨C,hC⟩ := contacts_compact.exists_bound_of_continuousOn Q.weight_smooth.continuous.continuousOn
  let W := |h| * |C| * 2
  let D := 16+2*W
  have hw : 0 ≤ W := by unfold W; positivity
  have hl : 16 ≤ D := by unfold D; linarith only [hw]
  obtain ⟨B,hB⟩ := Roll.reading_box S (exp (t+1)*2) (by linarith only [hl] : 1 ≤ D)
  refine ⟨B,?_⟩
  filter_upwards [Q.rollLaw_ae] with a ha
  let r := (a.2.1-a.2.2)/2
  let d := (a.2.2+r)/r
  let b := h*Q.weight a.2/r
  obtain ⟨hR,hr⟩ := contacts_radii ha.2
  have hr' : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ)<7/8) hr.1
  have hd : d ∈ Icc (3/2) 3 := Roll.orbit_ratio hR hr
  have hd' : 0 < d := by linarith only [hd.1]
  have hu : b ≤ W := by
    have h₁ : |Q.weight a.2| ≤ |C| := (hC _ ha.2).trans (le_abs_self _)
    have h₂ : 1 ≤ 2*r := by linarith only [show 7/8 ≤ r from hr.1]
    apply (div_le_iff₀ hr').mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)).trans (by
      unfold W
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h₂)
  have hn : exp (t+a.1.1)*r ∈ Ioc 0 (exp (t+1)*2) :=
    ⟨mul_pos (exp_pos _) hr',mul_le_mul (exp_le_exp.mpr (add_le_add_right ha.1.1.2 _))
      (hr.2.trans (by norm_num)) hr'.le (exp_pos _).le⟩
  have hx' : |-x| ≤ 1/32 := by rwa [abs_neg]
  have h₃ := closedBall_subset_closedBall (x := (0:ℂ)) hl
  constructor
  · exact hB _ hn (front d k b) (g (-x) '' rear d a.1.2)
      ((Roll.Front.window_frontSweep hd' hk b).sdiff (window_closedBall _ _))
      (Roll.Front.window_rear hd hx' _)
      ((front_ball hd' hk).trans ((ball_subset_ball (show 1+2*b ≤ D by
        unfold D; linarith only [hu])).trans ball_subset_closedBall))
      ((image_rear_bound hd hx' _).trans h₃)
  · exact hB _ hn (linear κ b) (g x '' rear d a.1.2)
      ⟨(open_linear _ _).measurableSet,isBounded_ball.subset (linear_ball hκ)⟩
      (Roll.Front.window_rear hd hx _)
      ((linear_ball hκ).trans ((ball_subset_ball (show 1+b ≤ D by
        unfold D; linarith only [hu,hw])).trans ball_subset_closedBall))
      ((image_rear_bound hd hx _).trans h₃)

theorem frontRead_integrable (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : k ≤ 1) :
    Integrable (Q.frontRead S t x k h) Q.rollLaw := by
  have := Q.rollLaw_finite
  obtain ⟨B,hB⟩ := Q.reading_bound S t h hx hk (κ := 0) le_rfl
  exact Integrable.of_bound (Q.frontRead_aemeasurable S t h hx hk).aestronglyMeasurable B
    (hB.mono fun _ he => he.1)

theorem linearRead_integrable (S : Finset Site → ℝ) (t h : ℝ)
    (hx : |x| ≤ 1/32) (hk : 0 ≤ κ) :
    Integrable (Q.linearRead S t x κ h) Q.rollLaw := by
  have := Q.rollLaw_finite
  obtain ⟨B,hB⟩ := Q.reading_bound S t h hx (k := 1) le_rfl hk
  exact Integrable.of_bound (Q.linearRead_aemeasurable S t h hx hk).aestronglyMeasurable B
    (hB.mono fun _ he => he.2)

end UniqueCFT.Selection.AngularProbe
end
