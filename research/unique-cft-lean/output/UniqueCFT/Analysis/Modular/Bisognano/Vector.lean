module

public import UniqueCFT.Analysis.Modular.Borchers.Amplitude
public import UniqueCFT.Analysis.Modular.Borchers.Total

/-!
# Modular identification of a single wedge vector

A bounded analytic vector crossing from a real standard subspace to
its symplectic complement must be its own modular orbit. Testing with
the canonical Gaussian analytic vectors reduces both identifications
to scalar strip rigidity. The proposed real-time evolution need not
already preserve the standard subspace.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex Borchers
open scoped Real InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The two edges belong to opposite real spaces. -/
structure Crossing (S : StandardSubspace E) (F : ℂ → E) : Prop where
  hol : DifferentiableOn ℂ F Borchers.interior
  cont : ContinuousOn F strip
  bound : ∃ C : ℝ, ∀ z ∈ strip, ‖F z‖ ≤ C
  lower : ∀ t : ℝ, F t ∈ S.toClosedSubmodule
  upper : ∀ t : ℝ, F (t + π * I) ∈ S.toClosedSubmodule.symplComp

namespace Crossing

variable {S : StandardSubspace E} {F : ℂ → E} {x : E} (h : Crossing S F)

def coefficient (S : StandardSubspace E) (x : E) (F : ℂ → E) (z : ℂ) : ℂ :=
  ⟪polar S (Borchers.orbit S z x), F z⟫_ℂ

include h

theorem lower_real (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    (coefficient S x F t).im = 0 := by
  rw [coefficient, ← inner_conj_symm, conj_im]
  have hu := polar_mem (S := S) (orbit_mem S t hx)
  rw [ClosedSubmodule.mem_symplComp_iff.mp hu _ (h.lower t), neg_zero]

theorem upper_real (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    (coefficient S x F (t + π * I)).im = 0 := by
  rw [coefficient, orbit_top_real S t hx, polar_twice]
  exact ClosedSubmodule.mem_symplComp_iff.mp (h.upper t) _ (orbit_mem S t hx)

theorem constant (hx : x ∈ S.toClosedSubmodule) (t : ℝ) :
    coefficient S x F t = coefficient S x F (π * I) := by
  have hd : DifferentiableOn ℂ (coefficient S x F) Borchers.interior :=
    ((pairing S).differentiable.comp (orbit_differentiable S x)).differentiableOn.clm_apply h.hol
  have hc : ContinuousOn (coefficient S x F) strip :=
    ((pairing S).continuous.comp (orbit_differentiable S x).continuous).continuousOn.clm_apply h.cont
  obtain ⟨A,hA,ha⟩ := orbit_bound S x
  obtain ⟨B,hb⟩ := h.bound
  have hu (z : ℂ) (hz : z ∈ strip) : ‖coefficient S x F z‖ ≤ A * B := by
    refine (norm_inner_le_norm _ _).trans ?_
    rw [(polar S).norm_map]
    exact mul_le_mul (ha z hz) (hb z hz) (norm_nonneg _) hA
  have ht : Continuous (fun s : ℝ => coefficient S x F s) :=
    hc.comp_continuous continuous_ofReal (fun _ => ⟨le_rfl,Real.pi_pos.le⟩)
  refine (dense_compl_singleton (0 : ℝ)).induction ?_ (isClosed_eq ht continuous_const) t
  intro s hs
  exact (strip_real_constant hd (hc.mono punctured_le)
    (C := A * B) (fun z hl hr _ => hu z ⟨hl,hr⟩)
    (fun u _ => h.lower_real hx u) (h.upper_real hx) s hs).1

theorem base (hx : x ∈ S.toClosedSubmodule) :
    coefficient S x F (π * I) = ⟪polar S (zeroOperator S x), F 0⟫_ℂ := by
  rw [← h.constant hx 0, coefficient, orbit_base, motion_zero, ofReal_zero]

/-- The real boundary motion is canonical on this vector. -/
theorem evolution (t : ℝ) : F t = motion S t (F 0) := by
  have he : motion S (-t) (F t) = F 0 := by
    apply test_ext S
    intro u hu
    have hh := (h.constant hu t).trans (h.base hu)
    rw [coefficient, orbit_base, polar_motion] at hh
    rw [← (motion S t).inner_map_map, ← motion_add, add_neg_cancel, motion_zero]
    exact hh
  rw [← he, ← motion_add, add_neg_cancel, motion_zero]

/-- The half-turn boundary value is canonical modular conjugation. -/
theorem reflection : F (π * I) = polar S (F 0) := by
  apply (polar S).injective
  rw [polar_twice]
  apply test_ext S
  intro u hu
  have hi := h.upper_real hu 0
  have he := h.base hu
  have ht : polar S (Borchers.orbit S (π * I) u) = zeroOperator S u := by
    have hp := orbit_top_real S 0 hu
    rw [orbit_base, motion_zero, ofReal_zero, zero_add] at hp
    rw [hp, polar_twice]
  rw [ofReal_zero, zero_add, coefficient, ht] at hi
  rw [coefficient, ht] at he
  have hj : ⟪polar S (zeroOperator S u), polar S (F (π * I))⟫_ℂ =
      ⟪F (π * I), zeroOperator S u⟫_ℂ := conjugation_inner S _ _
  rw [hj, ← inner_conj_symm, conj_eq_iff_im.mpr hi, he]

end Crossing

end UniqueCFT.Modular.Bisognano
end
