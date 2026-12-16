module

public import UniqueCFT.Entropy.Loop.Turn.Projection
public import UniqueCFT.Entropy.Loop.Fillet.Jacobian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The force integrated against depth can be bounded in one common
horizontal window. The arc and the tangent ray have disjoint images,
with tangency assigned to the first piece. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set MeasureTheory

variable {s t β R : ℝ} {F G : ℝ → ℝ}

private theorem project_integral {a b : ℝ} {f d : ℝ → ℝ} (hab : a ≤ b)
    (hc : Continuous f) (hm : StrictMonoOn f (Icc a b))
    (hd : ∀ x, HasDerivAt f (d x) x) (hp : ∀ x ∈ Ioc a b, 0 < d x)
    (hF : IntegrableOn F (Ioc a b)) (hG : IntegrableOn G (Ioc (f a) (f b)))
    (he : ∀ x ∈ Ioc a b, F x ≤ d x * G (f x)) :
    (∫ x in Ioc a b, F x) ≤ ∫ y in Ioc (f a) (f b), G y := by
  have hi := hm.injOn.mono Ioc_subset_Icc_self
  have hd' : ∀ x ∈ Ioc a b, HasDerivWithinAt f (d x) (Ioc a b) x :=
    fun x _ => (hd x).hasDerivWithinAt
  rw [←hc.continuousOn.image_Ioc_of_strictMonoOn hab hm,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hd' hi] at hG
  rw [←hc.continuousOn.image_Ioc_of_strictMonoOn hab hm,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc hd' hi]
  refine setIntegral_mono_on hF hG measurableSet_Ioc ?_
  intro x hx
  simpa only [smul_eq_mul,abs_of_pos (hp x hx)] using he x hx

private theorem arc_bound (h : AtAngle s t β)
    (hF : IntegrableOn F (Ioi 0)) (hG : IntegrableOn G (Ioc 0 (joinX s t β)))
    (ha : ∀ φ ∈ Ioc 0 β, R/2 * (sin φ * F (rise s φ)) ≤ cos (t+φ) * G (joinX s t φ)) :
    R/2 * (∫ y in Ioc 0 (rise s β), F y) ≤ ∫ x in Ioc 0 (joinX s t β), G x := by
  obtain ⟨hi,he⟩ := Fillet.rise_integral h.1 h.fillet F
  have hf := hi.mp (hF.mono_set (fun _ hx => hx.1))
  have hz : joinX s t 0 = 0 := by simp [joinX]
  have hk : IntegrableOn G (Ioc (joinX s t 0) (joinX s t β)) := by rwa [hz]
  rw [he,← integral_const_mul]
  have hd (φ : ℝ) : HasDerivAt (joinX s t) (s * cos (t+φ)) φ := by
    simpa only [joinX,mul_one] using!
      (((((hasDerivAt_id' φ).const_add t).sin).sub_const (sin t)).const_mul s)
  have hp (φ : ℝ) (hφ : φ ∈ Ioc 0 β) := mul_pos h.1 (h.cos_add (Ioc_subset_Icc_self hφ))
  have hc : Continuous (joinX s t) := by unfold joinX; fun_prop
  have hw := project_integral h.beta.1.le hc h.project_mono hd hp (hf.const_mul (R/2)) hk
  rw [hz] at hw
  apply hw
  intro φ hφ
  linarith only [mul_le_mul_of_nonneg_left (ha φ hφ) h.1.le]

private theorem ray_bound (h : AtAngle s t β) (hs : s ≤ R)
    (hF : IntegrableOn F (Ioi 0)) (hG : IntegrableOn G (Ioc (joinX s t β) (arm s t β (R/2)).re))
    (hg : ∀ x ∈ Ioc (joinX s t β) (arm s t β (R/2)).re, 0 ≤ G x)
    (hr : ∀ y ∈ Ioc (rise s β) (R/2), R * F y ≤ G (arm s t β y).re) :
    R/2 * (∫ y in Ioc (rise s β) (R/2), F y) ≤
      ∫ x in Ioc (joinX s t β) (arm s t β (R/2)).re, G x := by
  have hd (y : ℝ) : HasDerivAt (projectRay s t β) (projectSlope t β) y := by
    simpa only [projectRay,mul_one] using!
      ((((hasDerivAt_id' y).sub_const (rise s β)).const_mul (projectSlope t β)).const_add
        (joinX s t β))
  have hp : 0 < projectSlope t β := by linarith only [h.project_lower]
  have hc : Continuous (projectRay s t β) := by unfold projectRay; fun_prop
  have hm : StrictMono (projectRay s t β) :=
    fun x y hxy => add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy _) hp) _
  have hz : projectRay s t β (rise s β) = joinX s t β := by simp [projectRay]
  have hf : IntegrableOn F (Ioc (rise s β) (R/2)) :=
    hF.mono_set (fun _ hx => (rise_nonneg h.1.le β).trans_lt hx.1)
  rw [arm_ray h (h.rise_half hs),← hz] at hG hg ⊢
  rw [← integral_const_mul]
  refine project_integral (d := fun _ => projectSlope t β) (h.rise_half hs) hc (hm.strictMonoOn _)
    hd (fun _ _ => hp) (hf.const_mul _) hG ?_
  intro y hy
  have hk := hr y hy
  rw [arm_ray h hy.1.le] at hk
  have hl := hg _ ⟨hm hy.1,hm.monotone hy.2⟩
  linarith only [hk,mul_le_mul_of_nonneg_right h.project_lower hl]

private theorem split_horizontal {a b c : ℝ} (ha : a ≤ b) (hb : b ≤ c)
    (hi : IntegrableOn G (Ioc a c)) :
    (∫ x in Ioc a c, G x) = (∫ x in Ioc a b, G x) + ∫ x in Ioc b c, G x := by
  have hd : Disjoint (Ioc a b) (Ioc b c) :=
    disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
  rw [← setIntegral_union hd measurableSet_Ioc (hi.mono_set (Ioc_subset_Ioc_right hb))
    (hi.mono_set (Ioc_subset_Ioc_left ha)),Ioc_union_Ioc_eq_Ioc ha hb]

theorem horizontal_bound (h : AtAngle s t β) (hb : 1/8 ≤ β) (hs : s ≤ R)
    (hF : IntegrableOn F (Ioi 0)) (hG : IntegrableOn G (Ioo 0 (64*R)))
    (hg : ∀ x ∈ Ioo 0 (64*R), 0 ≤ G x)
    (ha : ∀ φ ∈ Ioc 0 β, R/2 * (sin φ * F (rise s φ)) ≤ cos (t+φ) * G (joinX s t φ))
    (hr : ∀ y ∈ Ioc (rise s β) (R/2), R * F y ≤ G (arm s t β y).re) :
    R/2 * (∫ y in Ioc 0 (R/2), F y) ≤ ∫ x in Ioo 0 (64*R), G x := by
  have hl := arm_join_le h (h.rise_half hs)
  have hu := arm_upper h hb hs (right_mem_Icc.mpr (h.rise_half hs))
  have hw : Ioc 0 (arm s t β (R/2)).re ⊆ Ioo 0 (64*R) :=
    fun _ hx => ⟨hx.1,hx.2.trans_lt (by linarith only [hu,hs,h.1])⟩
  have hi := hG.mono_set hw
  have hn : 0 ≤ᵐ[volume.restrict (Ioo 0 (64*R))] G :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hg x hx
  refine le_trans ?_ (setIntegral_mono_set hG hn hw.eventuallySubset)
  rw [split_horizontal (rise_nonneg h.1.le β) (h.rise_half hs)
      (hF.mono_set (fun _ hx => hx.1)),
    split_horizontal h.join_pos.le hl hi,mul_add]
  exact add_le_add (arc_bound h hF (hi.mono_set (Ioc_subset_Ioc_right hl)) ha)
    (ray_bound h hs hF (hi.mono_set (Ioc_subset_Ioc_left h.join_pos.le))
      (fun x hx => hg x (hw (Ioc_subset_Ioc_left h.join_pos.le hx))) hr)

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
