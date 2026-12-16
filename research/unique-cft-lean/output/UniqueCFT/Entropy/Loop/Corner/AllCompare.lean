module

public import UniqueCFT.Entropy.Loop.Corner.AllRay
import Mathlib.Tactic.Linarith

/-! Monotonicity of the horizontal pressure integral of one
shoulder. The common arc is compared at fixed height. The two
continuing rays are compared at the same arclength. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology

variable {S : Finset Site → ℝ} {M s β γ y x : ℝ}


theorem leftReading_nonneg (h : StripEntropy S M) (hb : β ∈ Ioo 0 (π/2)) (s y : ℝ) :
    0 ≤ leftReading S s β y :=
  Fillet.left_pressure_nonneg h.submod h.site ⟨hb.1,hb.2.trans (half_lt_self pi_pos)⟩ s y

theorem leftReading_le (h : StripEntropy S M) (he : ExteriorDecay S) (s β y : ℝ) :
    leftReading S s β y ≤ rootCost S (left s β) (-point s β y) :=
  pressure_le_inside h.submod h.site he (left_measurableSet _ _) _

theorem leftReading_integrable (h : StripEntropy S M) (he : ExteriorDecay S)
    (hb : β ∈ Ioo 0 (π/2))
    (hi : IntegrableOn (fun y => rootCost S (left s β) (-point s β y)) (Ioi 0)) :
    IntegrableOn (leftReading S s β) (Ioi 0) := by
  have hm : Measurable (leftReading S s β) :=
    measurable_pressure S (measurable_left measurable_const measurable_const)
      (measurable_point measurable_const measurable_const measurable_id').neg
  exact hi.mono_nonneg hm.aestronglyMeasurable (.of_forall (leftReading_nonneg h hb s))
    (.of_forall (leftReading_le h he s β))

theorem corner_pressure_mono (h : StripEntropy S M) (hb : β ∈ Ioo 0 (π/2))
    (hg : γ ∈ Ioo 0 (π/2)) (hu : β ≤ γ) (s : ℝ) (z : ℂ) :
    pressure S (left s β) z ≤ pressure S (left s γ) z :=
  pressure_antitone h.submod h.site (left_measurableSet _ _) (left_measurableSet _ _)
    (left_antitone s hb.1 hu (hg.2.trans (half_lt_self pi_pos))) _

theorem leftReading_circle_mono (h : StripEntropy S M) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hg : γ ∈ Ioo 0 (π/2)) (hu : β ≤ γ)
    (hy : y ≤ rise s β) : leftReading S s β y ≤ leftReading S s γ y := by
  have hr := rise_le hs (hg.2.trans (half_lt_self pi_pos)) ⟨hb.1.le,hu⟩
  rw [leftReading,leftReading,point,point,arc_abscissa hb hy,arc_abscissa hg (hy.trans hr)]
  exact corner_pressure_mono h hb hg hu s _

theorem sideReading_mono (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hb : β ∈ Ioo 0 (π/2)) (hg : γ ∈ Ioo 0 (π/2)) (hu : β ≤ γ)
    (s : ℝ) (hx : 0 < x) : sideReading S s β x ≤ sideReading S s γ x := by
  have hh : 0 ≤ pressure S (left s β) (x : ℂ) := by
    rw [← side_eq hf hb s hx]
    exact leftReading_nonneg h hb s _
  exact mul_le_mul (sin_le_sin_of_le_of_le_pi_div_two
    ((neg_nonpos.mpr pi_div_two_pos.le).trans hb.1.le) hg.2.le hu)
    (corner_pressure_mono h hb hg hu s _) hh (acute_sine hg).le

theorem leftReading_split (hf : Inner.FlipInvariant S) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hi : IntegrableOn (leftReading S s β) (Ioi 0)) :
    (∫ y in Ioi (0:ℝ), leftReading S s β y) =
      (∫ y in Ioc 0 (rise s β), leftReading S s β y) +
      ∫ x in Ioi (0:ℝ), sideReading S s β x := by
  have h₁ : IntegrableOn (leftReading S s β) (Ioc 0 (rise s β)) :=
    hi.mono_set Ioc_subset_Ioi_self
  have h₂ := hi.mono_set (Ioi_subset_Ioi (rise_nonneg hs β))
  have hv := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi h₁ h₂
  rwa [Ioc_union_Ioi_eq_Ioi (rise_nonneg hs β),(side_change hf hb s).2] at hv

theorem leftReading_mono (h : StripEntropy S M) (hf : Inner.FlipInvariant S) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hg : γ ∈ Ioo 0 (π/2)) (hu : β ≤ γ)
    (hi : IntegrableOn (leftReading S s β) (Ioi 0))
    (hj : IntegrableOn (leftReading S s γ) (Ioi 0)) :
    (∫ y in Ioi (0:ℝ), leftReading S s β y) ≤ ∫ y in Ioi (0:ℝ), leftReading S s γ y := by
  rw [leftReading_split hf hs hb hi,leftReading_split hf hs hg hj]
  apply add_le_add
  · have hr := rise_le hs (hg.2.trans (half_lt_self pi_pos)) ⟨hb.1.le,hu⟩
    have hh : Ioc 0 (rise s β) ⊆ Ioc 0 (rise s γ) := Ioc_subset_Ioc_right hr
    have h₁ := hi.mono_set (Ioc_subset_Ioi_self : Ioc 0 (rise s β) ⊆ Ioi 0)
    have h₂ := hj.mono_set (Ioc_subset_Ioi_self : Ioc 0 (rise s γ) ⊆ Ioi 0)
    exact (integral_mono_ae h₁ (h₂.mono_set hh) ((ae_restrict_mem measurableSet_Ioc).mono
      fun _ hy => leftReading_circle_mono h hs hb hg hu hy.2)).trans
      (setIntegral_mono_set h₂ (.of_forall (leftReading_nonneg h hg s))
        (.of_forall fun _ hy => hh hy))
  exact integral_mono_ae ((side_change hf hb s).1.mp
    (hi.mono_set (Ioi_subset_Ioi (rise_nonneg hs β)))) ((side_change hf hg s).1.mp
    (hj.mono_set (Ioi_subset_Ioi (rise_nonneg hs γ))))
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => sideReading_mono h hf hb hg hu s hx)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
