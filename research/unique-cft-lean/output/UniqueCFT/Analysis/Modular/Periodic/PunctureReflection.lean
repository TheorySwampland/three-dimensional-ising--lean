module

public import UniqueCFT.Analysis.Modular.Periodic.StripLine
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Topology.Piecewise

/-! Reflection through the real axis across which a single boundary
value may be missing. The reflected function is holomorphic off the
puncture, so boundedness allows the missing value to be filled. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Strip

open Complex Set Function Filter
open scoped Topology ComplexConjugate

variable {F : ℂ → ℂ} {a C : ℝ}

/-- Reflection across the lower edge of the strip. -/
def reflect (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then F z else conj (F (conj z))

theorem continuousOn_reflect
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a ∧ z ≠ 0})
    (hl : ∀ t : ℝ, t ≠ 0 → (F t).im = 0) :
    ContinuousOn (reflect F) ({z | -a ≤ z.im ∧ z.im ≤ a} \ {0}) := by
  apply ContinuousOn.if
  · intro z hz
    have he : 0 = z.im := frontier_le_subset_eq continuous_const continuous_im hz.2
    have he' := conj_eq_iff_im.mpr he.symm
    have hu := conj_eq_iff_re.mp he'
    have hn : z.re ≠ 0 := fun h => hz.1.2 (hu.symm.trans (by rw [h, ofReal_zero]))
    rw [he']
    exact (conj_eq_iff_im.mpr (by simpa only [hu] using hl z.re hn)).symm
  · apply hc.mono
    intro z hz
    have hp : IsClosed {w : ℂ | 0 ≤ w.im} := isClosed_le continuous_const continuous_im
    exact ⟨hp.closure_subset hz.2, hz.1.1.2, hz.1.2⟩
  · refine continuous_star.comp_continuousOn (hc.comp continuous_star.continuousOn ?_)
    intro z hz
    have hp : IsClosed {w : ℂ | w.im ≤ 0} := isClosed_le continuous_im continuous_const
    have he : z.im ≤ 0 := closure_minimal
      (show {w : ℂ | ¬0 ≤ w.im} ⊆ {w : ℂ | w.im ≤ 0} from
        fun _ h => (not_le.mp h).le) hp hz.2
    change 0 ≤ (conj z).im ∧ (conj z).im ≤ a ∧ conj z ≠ 0
    rw [conj_im]
    exact ⟨neg_nonneg.mpr he, neg_le.mp hz.1.1.1, by simpa using (show z ≠ 0 from hz.1.2)⟩

/-- The origin is now an isolated singularity in an open strip. -/
theorem differentiableOn_reflect
    (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a ∧ z ≠ 0})
    (hl : ∀ t : ℝ, t ≠ 0 → (F t).im = 0) :
    DifferentiableOn ℂ (reflect F) ({z | -a < z.im ∧ z.im < a} \ {0}) := by
  have ho : IsOpen {z : ℂ | -a < z.im ∧ z.im < a} := isOpen_Ioo.preimage continuous_im
  have hp : IsOpen {z : ℂ | 0 < z.im ∧ z.im < a} := isOpen_Ioo.preimage continuous_im
  refine differentiableOn_of_horizontal (a := 0) (ho.sdiff isClosed_singleton)
    ((continuousOn_reflect hc hl).mono
      (fun _ h => ⟨⟨h.1.1.le, h.1.2.le⟩, h.2⟩)) ?_
  intro z hz hn
  rcases lt_or_gt_of_ne hn with h | h
  · have he : 0 < (conj z).im ∧ (conj z).im < a := by
      rw [conj_im]
      exact ⟨neg_pos.mpr h, neg_lt.mp hz.1.1⟩
    have h' : DifferentiableAt ℂ (conj ∘ F ∘ conj) z :=
      differentiableAt_conj_conj_iff.mpr (hd.differentiableAt (hp.mem_nhds he))
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [continuous_im.continuousAt.eventually (gt_mem_nhds h)]
      with w hw using ite_eq_right (not_le.mpr hw)
  · refine (hd.differentiableAt (hp.mem_nhds ⟨h, hz.1.2⟩)).congr_of_eventuallyEq ?_
    filter_upwards [continuous_im.continuousAt.eventually (lt_mem_nhds h)]
      with w hw using ite_eq_left (le_of_lt hw)

theorem fill_reflection (ha : 0 < a)
    (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a ∧ z ≠ 0})
    (hb : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ a → z ≠ 0 → ‖F z‖ ≤ C)
    (hl : ∀ t : ℝ, t ≠ 0 → (F t).im = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H {z | -a < z.im ∧ z.im < a} ∧
      ContinuousOn H {z | -a ≤ z.im ∧ z.im ≤ a} ∧
      (∀ z : ℂ, -a ≤ z.im → z.im ≤ a → ‖H z‖ ≤ max C ‖H 0‖) ∧
      (∀ z : ℂ, z ≠ 0 → H z = reflect F z) := by
  have hh (z : ℂ) (hu : -a ≤ z.im) (hv : z.im ≤ a) (hn : z ≠ 0) : ‖reflect F z‖ ≤ C := by
    rw [reflect]
    split
    · exact hb z ‹_› hv hn
    · rw [norm_conj]
      exact hb _ (by rw [conj_im]; exact neg_nonneg.mpr (not_le.mp ‹_›).le)
        (by rw [conj_im]; exact neg_le.mp hu) (by simpa using hn)
  have ho : IsOpen {z : ℂ | -a < z.im ∧ z.im < a} := isOpen_Ioo.preimage continuous_im
  have hz : {z : ℂ | -a < z.im ∧ z.im < a} ∈ 𝓝 (0 : ℂ) :=
    ho.mem_nhds ⟨neg_neg_of_pos ha, ha⟩
  let H := update (reflect F) 0 (limUnder (𝓝[≠] 0) (reflect F))
  have he (z : ℂ) (hn : z ≠ 0) : H z = reflect F z := update_of_ne hn _ _
  have hd' : DifferentiableOn ℂ H {z | -a < z.im ∧ z.im < a} := by
    refine differentiableOn_update_limUnder_of_bddAbove hz (differentiableOn_reflect hd hc hl)
      ⟨C, ?_⟩
    rintro _ ⟨z, h, rfl⟩
    exact hh z h.1.1.le h.1.2.le h.2
  refine ⟨H, hd', ?_, ?_, he⟩
  · intro z h
    by_cases hn : z = 0
    · subst z
      exact (hd'.differentiableAt hz).continuousAt.continuousWithinAt
    · have h' := (continuousOn_reflect hc hl) z ⟨h, hn⟩
      have hu := h'.congr (fun w hw => he w hw.2) (he z hn)
      exact hu.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hn)))
  · intro z hu hv
    by_cases hn : z = 0
    · subst z
      exact le_max_right _ _
    · rw [he z hn]
      exact (hh z hu hv hn).trans (le_max_left _ _)

end UniqueCFT.Modular.Strip
end
