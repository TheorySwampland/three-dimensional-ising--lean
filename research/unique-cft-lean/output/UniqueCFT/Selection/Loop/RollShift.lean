module

public import UniqueCFT.Selection.Loop.RollColumn
public import UniqueCFT.Geometry.Roll.Shear

/-! The translated arc integral is paid for by a multiple of the
original tested interior, with constants independent of the cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open MeasureTheory Real Set Filter Geometry.Roll.Slab Entropy Entropy.Sweep
open scoped NNReal

namespace Loop

variable {z : Pair} {κ s : ℝ}

def goodPairs : Set Pair := {z | z.2 ∈ Icc (3/4) (5/4) ∧
  (z.1-z.2)/2 ∈ Icc (3/4) (5/4)}

theorem goodPairs_measurable : MeasurableSet goodPairs :=
  (measurableSet_Icc.preimage measurable_snd).inter
    (measurableSet_Icc.preimage ((measurable_fst.sub measurable_snd).div_const 2))

theorem move_fst (z : Pair) (κ s : ℝ) :
    ((z + move κ s).1-(z + move κ s).2)/2 = (z.1-z.2)/2 + κ*s := by
  simp only [Prod.fst_add,Prod.snd_add,move]
  ring

theorem move_snd (z : Pair) (κ s : ℝ) : (z + move κ s).2 = z.2 - κ*s := by
  rw [Prod.snd_add,sub_eq_add_neg]
  rfl

theorem move_good (hz : z ∈ contacts) (hk : |κ| ≤ 1) (hs : s ∈ Icc 0 (1/8)) :
    z + move κ s ∈ goodPairs := by
  obtain ⟨hR,hr⟩ := contacts_radii hz
  have hb : |κ*s| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_mul_of_nonneg_right hk hs.1).trans (by simpa using hs.2)
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  unfold goodPairs
  rw [mem_ofPred_eq,move_fst,move_snd]
  exact ⟨⟨by linarith [hR.1],by linarith [hR.2]⟩,by linarith [hr.1],by linarith [hr.2]⟩

theorem contacts_good : contacts ⊆ goodPairs := by
  intro z hz
  obtain ⟨hR,hr⟩ := contacts_radii hz
  exact ⟨⟨by linarith [hR.1],by linarith [hR.2]⟩,by linarith [hr.1],by linarith [hr.2]⟩

theorem arcValue_nonneg {S : Finset Site → ℝ} {M β : ℝ} (h : StripEntropy S M)
    (t : ℝ) (hβ : 0 ≤ β) {a : RollPoint} (hp : a.1.2 ∈ phases) (hz : a.2 ∈ goodPairs) :
    0 ≤ arcValue S t β a :=
  Roll.interior_nonneg h (exp_pos _) (by linarith [hz.2.1]) (by linarith [hz.2.2,hz.1.1])
    (phases_bound hp) hβ

end Loop

namespace AngularProbe

open Loop

variable {P : AngularProfile} {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)
  {S : Finset Site → ℝ} {M β h κ : ℝ} {L : ℝ≥0}

def arcFlow (S : Finset Site → ℝ) (t β h κ : ℝ) (a : RollPoint) :=
  ∫ s in (0:ℝ)..(h*Q.weight a.2), Roll.interior S (exp (t+a.1.1)) (a.2.2-κ*s)
    ((a.2.1-a.2.2)/2+κ*s) a.1.2 β

theorem arcFlow_eq (S : Finset Site → ℝ) (t β h κ : ℝ) (a : RollPoint) :
    Q.arcFlow S t β h κ a =
      ∫ s in (0:ℝ)..(h*Q.weight a.2), arcValue S t β (a.1,a.2 + move κ s) := by
  simp only [arcFlow,arcValue,move_fst]
  simp only [move_snd]

variable {Q}

theorem Centered.arcFlow_measurable (hQ : Q.Centered) (hs : StripEntropy S M) (t β κ : ℝ)
    (hh : 0 ≤ h) : Measurable (Q.arcFlow S t β h κ) := by
  let g (q : RollPoint × ℝ) := arcValue S t β (q.1.1,q.1.2 + move κ q.2)
  let A : Set (RollPoint × ℝ) := {q | q.2 ∈ Ioc 0 (h*Q.weight q.1.2)}
  have hm : Measurable g := (arcValue_measurable hs t β).comp
    (show Measurable (fun q : RollPoint × ℝ => (q.1.1,q.1.2 + move κ q.2)) by unfold move; fun_prop)
  have ha : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd
      (measurable_const.mul (Q.weight_smooth.continuous.measurable.comp measurable_fst.snd)))
  have he : Q.arcFlow S t β h κ = fun a => ∫ s, A.indicator g (a,s) := by
    funext a
    rw [arcFlow_eq,intervalIntegral.integral_of_le (mul_nonneg hh (hQ.weight_nonneg a.2)),
      ← integral_indicator measurableSet_Ioc]
    rfl
  rw [he]
  exact (hm.indicator ha).stronglyMeasurable.integral_prod_right'.measurable

theorem Centered.arcFlow_integrable (hQ : Q.Centered) (hs : StripEntropy S M) (t β : ℝ)
    (hh : 0 ≤ h) (hw : ∀ z, h*Q.weight z ≤ 1/8) (hk : |κ| ≤ 1) :
    Integrable (Q.arcFlow S t β h κ) Q.rollLaw := by
  have := Q.rollLaw_finite
  obtain ⟨B,hB,hu⟩ := arcValue_bounded hs.site t β
  apply Integrable.of_bound (hQ.arcFlow_measurable hs t β κ hh).aestronglyMeasurable (B*(1/8))
  filter_upwards [Q.rollLaw_ae] with a ha
  have hp := mul_nonneg hh (hQ.weight_nonneg a.2)
  rw [arcFlow_eq, intervalIntegral.integral_of_le hp]
  apply le_trans (norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top (C := B) ?_)
  · rw [Real.volume_real_Ioc_of_le hp,sub_zero]
    exact mul_le_mul_of_nonneg_left (hw _) hB.le
  · intro s h'
    exact hu _ ha.1.1 (move_good ha.2 hk ⟨h'.1.le,h'.2.trans (hw _)⟩).2

theorem Centered.shear_slice (hQ : Q.Centered) (hs : StripEntropy S M) (t : ℝ)
    (hβ : 0 ≤ β) (hL : LipschitzWith L Q.weight) (hh : 0 ≤ h)
    (hw : ∀ z, h*Q.weight z ≤ 1/8) (hk : |κ| ≤ 1) (hl : h*L*|κ| < 1)
    {a : Pair} (hv : a.1 ∈ Icc (-1:ℝ) 1) (hp : a.2 ∈ phases) :
    h/(1+h*L*|κ|) * (∫ z in contacts, Q.weight z * arcValue S t β (a,z)) ≤
      (∫ z in contacts, Q.arcFlow S t β h κ (a,z)) ∧
    (∫ z in contacts, Q.arcFlow S t β h κ (a,z)) ≤
      h/(1-h*L*|κ|) * (∫ z in contacts, Q.weight z * arcValue S t β (a,z)) := by
  let f := goodPairs.indicator (fun z => arcValue S t β (a,z))
  have hf : Measurable f :=
    ((arcValue_measurable hs t β).comp measurable_prodMk_left).indicator goodPairs_measurable
  have hn (z : Pair) : 0 ≤ f z := by
    by_cases hz : z ∈ goodPairs
    · rw [show f z = _ from Set.indicator_of_mem hz _]
      exact arcValue_nonneg hs t hβ hp hz
    · exact (Set.indicator_of_notMem hz _).ge
  obtain ⟨B,hB,hu⟩ := arcValue_bounded hs.site t β
  have hb (z : Pair) : |f z| ≤ B := by
    unfold f
    by_cases hz : z ∈ goodPairs
    · rw [Set.indicator_of_mem hz]
      exact hu _ hv hz.2
    · simpa [hz] using hB.le
  have he : (∫ z in contacts, Q.weight z * arcValue S t β (a,z)) =
      ∫ z, Q.weight z * f z := by
    rw [← integral_indicator (show MeasurableSet contacts from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ contacts
    · unfold f
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem (contacts_good hz)]
    · rw [Set.indicator_of_notMem hz, not_not.mp (mt hQ.weight_mem hz),zero_mul]
  have ht : (∫ z in contacts, Q.arcFlow S t β h κ (a,z)) =
      ∫ z, ∫ s in (0:ℝ)..(h*Q.weight z), f (z + move κ s) := by
    rw [← integral_indicator (show MeasurableSet contacts from measurableSet_Icc)]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ contacts
    · rw [Set.indicator_of_mem hz,arcFlow_eq]
      have hh' := mul_nonneg hh (hQ.weight_nonneg z)
      rw [intervalIntegral.integral_of_le hh',intervalIntegral.integral_of_le hh']
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
      exact (Set.indicator_of_mem (move_good hz hk ⟨hs'.1.le,hs'.2.trans (hw _)⟩)
        (fun y => arcValue S t β (a,y))).symm
    · rw [Set.indicator_of_notMem hz, not_not.mp (mt hQ.weight_mem hz), mul_zero,
        intervalIntegral.integral_same]
  rw [he,ht]
  exact shear hL hQ.weight_compact hQ.weight_nonneg hh hl hf hn hb

end AngularProbe
end UniqueCFT.Selection
end
