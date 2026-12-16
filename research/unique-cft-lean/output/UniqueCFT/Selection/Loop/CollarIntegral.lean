module

public import UniqueCFT.Selection.Loop.CollarSlice
public import UniqueCFT.Selection.Loop.LinearLaw
import Mathlib.Analysis.Real.Pi.Bounds

/-! Both polar bands are integrated on the same physical law. The
probe term can be bounded on the whole radius box before the integral,
so no selection of an exact continuum patch has to be measurable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Real Set Filter Entropy Entropy.Sweep Loop Geometry.Collar
open scoped NNReal

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] {Q : AngularProbe P Ω}
    {S : Finset Site → ℝ} {M b δ τ h y E : ℝ} {L : ℝ≥0}

def collarFlow (Q : AngularProbe P Ω) (S : Finset Site → ℝ) (t b δ h : ℝ) (a : RollPoint) :=
  Q.arcFlow S t (2*δ) h (-(Probe.slope b δ)) a -
  Q.arcFlow S t (2*b) h (-(Probe.slope b δ)) a

theorem Centered.collarFlow_integrable (hQ : Q.Centered) (hs : StripEntropy S M) (t : ℝ)
    (g : Probe.Valid b δ) (hh : 0 ≤ h) (hw : ∀ z, h*Q.weight z ≤ 1/8) :
    Integrable (Q.collarFlow S t b δ h) Q.rollLaw := by
  have hk : |-(Probe.slope b δ)| ≤ 1 := by
    rw [abs_neg,abs_of_pos g.slope_mem.1]
    exact g.slope_mem.2.le
  exact (hQ.arcFlow_integrable hs t _ hh hw hk).sub (hQ.arcFlow_integrable hs t _ hh hw hk)

theorem Centered.collar_flow (hQ : Q.Centered) (H : LoopData P S M) (t : ℝ)
    (g : Probe.Short 1 b δ τ) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8)
    (ht : ∀ z ∈ contacts, h*Q.weight z ≤ (z.1-z.2)/2*τ) (hl : h*L ≤ 1/2) :
    h/2*(Q.fixed H t (2*b) - Q.fixed H t (2*δ)) ≤
      ∫ a, Q.collarFlow S t b δ h a ∂Q.rollLaw := by
  have := Q.rollBase_finite
  have := contacts_finite
  have hd : 2*δ ≤ 2*b := by linarith only [g.cut.2,g.width.1]
  have hb : 2*b ∈ Ioc (0:ℝ) π :=
    ⟨by linarith only [g.width.1],by linarith only [g.width.2,pi_gt_three]⟩
  have hδ : 2*δ ∈ Ioc (0:ℝ) π := ⟨by linarith only [g.cut.1],hd.trans hb.2⟩
  rw [fixed,fixed,(Q.column H t).fixed_eq hb,(Q.column H t).fixed_eq hδ,
    sub_sub_sub_cancel_left]
  have hk : |-(Probe.slope b δ)| ≤ 1 := by
    rw [abs_neg,abs_of_pos g.toValid.slope_mem.1]
    exact g.toValid.slope_mem.2.le
  have hf : h/2 ≤ h/(1+h*L*|-(Probe.slope b δ)|) := by
    apply div_le_div_of_nonneg_left hh (by positivity)
    linarith only [hl,mul_le_of_le_one_right (mul_nonneg hh L.coe_nonneg) hk]
  refine (mul_le_mul_of_nonneg_right hf
    (sub_nonneg.mpr ((Q.column H t).interior_anti hδ hb hd))).trans ?_
  have ia := Q.weighted_integrable H.entropy t (2*δ)
  have ib := Q.weighted_integrable H.entropy t (2*b)
  have ic := hQ.collarFlow_integrable H.entropy t g.toValid hh hw
  have id : Integrable (fun a => Q.weight a.2 * arcValue S t (2*δ) a -
      Q.weight a.2 * arcValue S t (2*b) a) Q.rollLaw := ia.sub ib
  rw [hQ.column_interior H t hδ.2,hQ.column_interior H t hb.2,← integral_sub ia ib]
  unfold rollLaw at ic id ⊢
  rw [integral_prod _ ic,integral_prod _ id,← integral_const_mul]
  apply integral_mono_ae (id.integral_prod_left.const_mul _) ic.integral_prod_left
  filter_upwards [Q.rollBase_ae] with a ha
  exact hQ.collar_slice H.entropy t g hL hh hw ht hl ha.1 ha.2

theorem Centered.collar_integral (hQ : Q.Centered) (H : LoopData P S M) (t : ℝ)
    (g : Probe.Short 1 b δ τ) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8)
    (ht : ∀ z ∈ contacts, h*Q.weight z ≤ (z.1-z.2)/2*τ) (hl : h*L ≤ 1/2)
    (hy : ∀ z ∈ contacts, 4*(h*Q.weight z) ≤ y*((z.1-z.2)/2))
    (hp : ∀ v ∈ Icc (-1:ℝ) 1, ∀ r ∈ Icc (7/8:ℝ) (9/8),
      Roll.probeFee S (exp (t+v)*r) b δ τ ≤ E)
    (hi : Integrable (Remote.bill S t y (Probe.margin b δ) (Probe.slope b δ) h Q) Q.rollLaw) :
    b/16*(h/2*(Q.fixed H t (2*b) - Q.fixed H t (2*δ))) ≤
      2*(Q.rollLaw.real univ*E +
        ∫ a, Remote.bill S t y (Probe.margin b δ) (Probe.slope b δ) h Q a ∂Q.rollLaw) := by
  have := Q.rollLaw_finite
  have ib := hQ.collarFlow_integrable H.entropy t g.toValid hh hw
  have ie : Integrable (fun _ => E) Q.rollLaw := integrable_const _
  refine (mul_le_mul_of_nonneg_left (hQ.collar_flow H t g hL hh hw ht hl)
    (div_nonneg g.width.1.le (by norm_num))).trans ?_
  rw [← smul_eq_mul (Q.rollLaw.real univ) E,← integral_const,← integral_add ie hi,← integral_const_mul,
    ← integral_const_mul]
  apply integral_mono_ae (ib.const_mul _) ((ie.add hi).const_mul _)
  filter_upwards [Q.rollLaw_ae] with a ha
  obtain ⟨hR,hr⟩ := contacts_radii ha.2
  have h₁ := hp _ ha.1.1 _ hr
  have h₂ := Roll.collar_difference H.entropy H.flip (exp_pos (t+a.1.1))
    (show 0 < (a.2.1-a.2.2)/2 by linarith only [hr.1])
    (show (a.2.1-a.2.2)/2 ≤ 2*a.2.2 by linarith only [hr.2,hR.1])
    (by linarith only [hR.2,hr.1]) (phases_bound ha.1.2) g
    ⟨mul_nonneg hh (hQ.weight_nonneg _),ht _ ha.2⟩ (hy _ ha.2)
  simp only [collarFlow,arcFlow,neg_mul,sub_neg_eq_add,← sub_eq_add_neg]
  exact h₂.trans (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) (by norm_num))

end UniqueCFT.Selection.AngularProbe
end
