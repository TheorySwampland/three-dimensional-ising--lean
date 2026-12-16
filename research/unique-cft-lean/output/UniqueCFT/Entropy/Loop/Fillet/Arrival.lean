module

public import UniqueCFT.Entropy.Loop.Fillet.Platform
public import UniqueCFT.Entropy.Repair.Tie
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! A monotone graph swept upward on a bounded horizontal interval.
The last parameter realizing a height is a measurable arrival time,
including on vertical fibres with stationary subintervals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Filter TwoSided

def under (f : ℝ → ℝ → ℝ) (t : ℝ) := {z : ℂ | z.im < f t z.re}

def band (f : ℝ → ℝ → ℝ) (a b l : ℝ) :=
  {z : ℂ | z.re ∈ Ioo (-l) 0 ∧ z.im ∈ Ico (f a z.re) (f b z.re)}

def last (f : ℝ → ℝ → ℝ) (a b : ℝ) (z : ℂ) :=
  sSup {t ∈ Icc a b | f t z.re = z.im}

open Classical in
def entry (f : ℝ → ℝ → ℝ) (a b l : ℝ) (z : ℂ) :=
  if z ∈ band f a b l then last f a b z else a

def UntiedEdge (h : ℝ → ℝ) : Prop :=
  ∀ z : ℂ, z.im = h z.re → ∀ᵐ v ∂orientation, ∀ i : Site, i ≠ 0 →
    (z + rotation v (embed i)).im ≠ h (z + rotation v (embed i)).re

structure Path (f : ℝ → ℝ → ℝ) (a b : ℝ) : Prop where
  order : a ≤ b
  measurable : Measurable (Function.uncurry f)
  continuous : ∀ x, ContinuousOn (fun t => f t x) (Icc a b)
  increasing : ∀ x, MonotoneOn (fun t => f t x) (Icc a b)
  untied : ∀ t ∈ Icc a b, UntiedEdge (f t)
  right : ∀ x, 0 ≤ x → f b x = f a x

variable {f : ℝ → ℝ → ℝ} {a b l t : ℝ} {z : ℂ}

namespace Path

variable (h : Path f a b)
include h

theorem at_time (t : ℝ) : Measurable (f t) :=
  h.measurable.comp (measurable_const.prodMk measurable_id')

theorem below (t : ℝ) : MeasurableSet (under f t) :=
  measurableSet_lt Complex.measurable_im ((h.at_time t).comp Complex.measurable_re)

theorem strip (l : ℝ) : MeasurableSet (band f a b l) :=
  (Complex.measurable_re measurableSet_Ioo).inter
    ((measurableSet_le ((h.at_time a).comp Complex.measurable_re) Complex.measurable_im).inter
      (measurableSet_lt Complex.measurable_im ((h.at_time b).comp Complex.measurable_re)))

theorem entry_mem (hz : z ∈ band f a b l) :
    entry f a b l z ∈ Icc a b ∧ f (entry f a b l z) z.re = z.im := by
  let T := {r ∈ Icc a b | f r z.re = z.im}
  have ht : T.Nonempty := by
    obtain ⟨r,hr,he⟩ := intermediate_value_Icc h.order (h.continuous z.re)
      (show z.im ∈ Icc (f a z.re) (f b z.re) from ⟨hz.2.1,hz.2.2.le⟩)
    exact ⟨r,hr,he⟩
  have hc : IsClosed T :=
    (h.continuous z.re).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  rw [entry,ite_eq_left hz]
  exact hc.csSup_mem ht (bddAbove_Icc.mono (fun _ h => h.1))

theorem entry_lt (hz : z ∈ band f a b l) (ht : t ∈ Icc a b) :
    entry f a b l z < t ↔ z.im < f t z.re := by
  obtain ⟨hp,he⟩ := h.entry_mem hz
  constructor
  · intro hu
    refine lt_of_le_of_ne (he.ge.trans (h.increasing z.re hp ht hu.le)) ?_
    intro heq
    apply (not_le.mpr hu)
    rw [entry,ite_eq_left hz,last]
    exact le_csSup (bddAbove_Icc.mono (fun _ h => h.1)) ⟨ht,heq.symm⟩
  intro hy
  exact lt_of_not_ge fun hle => (not_le.mpr hy) ((h.increasing z.re ht hp hle).trans_eq he)

theorem entry_le (l : ℝ) (z : ℂ) : entry f a b l z ∈ Icc a b := by
  by_cases hz : z ∈ band f a b l
  · exact (h.entry_mem hz).1
  rw [entry,ite_eq_right hz]
  exact left_mem_Icc.mpr h.order

theorem measurable_entry (l : ℝ) : Measurable (entry f a b l) := by
  apply measurable_of_Iio
  intro t
  rcases le_or_gt t a with ht | ht
  · rw [show entry f a b l ⁻¹' Iio t = ∅ from eq_empty_of_forall_notMem fun z hz =>
      (not_lt.mpr (ht.trans (h.entry_le l z).1)) hz]
    exact MeasurableSet.empty
  rcases lt_or_ge b t with hu | hu
  · rw [show entry f a b l ⁻¹' Iio t = univ from eq_univ_of_forall fun z =>
      ((h.entry_le l z).2.trans_lt hu)]
    exact MeasurableSet.univ
  have he : entry f a b l ⁻¹' Iio t = (band f a b l)ᶜ ∪ under f t := by
    ext z
    by_cases hz : z ∈ band f a b l
    · simp only [mem_preimage,mem_Iio,h.entry_lt hz ⟨ht.le,hu⟩,mem_union,mem_compl_iff,hz,
        not_true_eq_false,false_or]
      rfl
    simp only [mem_preimage,mem_Iio,entry,ite_false,ht,mem_union,mem_compl_iff,
      not_false_eq_true,hz,true_or]
  rw [he]
  exact (h.strip l).compl.union (h.below t)

theorem no_ties (l : ℝ) : Untied (band f a b l) (entry f a b l) := by
  filter_upwards [ae_restrict_mem (h.strip l)] with z hz
  obtain ⟨ht,he⟩ := h.entry_mem hz
  filter_upwards [h.untied _ ht z he.symm] with v hv i hi hi' he'
  exact hv i hi (by rw [←he']; exact (h.entry_mem hi').2.symm)

end Path
end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
