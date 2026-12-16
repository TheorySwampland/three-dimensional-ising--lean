module

public import UniqueCFT.Geometry.Wedge.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A quadratic shift for unbounded cuts

A continuous subquadratic profile can have neither an upper nor a lower
constant bound. Adding a positive quadratic restores admissibility.
The resulting change of algebra is exact even without a lower bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

variable {f g : Profile} {a : ℝ}

theorem Subquadratic.lift (hf : Subquadratic f) (hc : Continuous f) (ha : 0 < a) :
    Allowed (f + quad a) := by
  obtain ⟨u, v, hu, hv, h⟩ := hf.approx_signed hc ha
  obtain ⟨A, _, hA⟩ := hu.height
  obtain ⟨B, _, hB⟩ := hv.height
  refine ⟨⟨-B-a, fun y => ?_⟩,
    ⟨_, ⟨a+a, 0, A+a, add_pos ha ha, rfl⟩, fun y => ?_⟩⟩
  · have h₁ := (abs_le.mp (h y)).2
    simp only [Pi.add_apply, Pi.sub_apply, quad_apply] at *
    linarith only [h₁, hu.nonneg y, hB y]
  · have h₁ := (abs_le.mp (h y)).1
    simp only [Pi.add_apply, Pi.sub_apply, quad_apply, parabola, sub_zero] at *
    linarith only [h₁, hv.nonneg y, hA y]

theorem Subquadratic.curvature (hf : Subquadratic f) (hc : Continuous f)
    {p : Point} (hp : p ∈ region (f + quad a)) : a < p.1⁻¹ := by
  obtain ⟨u, hu, he⟩ := earlier hp
  have hh : (p.1+u)⁻¹ < p.1⁻¹ := by
    simpa only [one_div] using
      (one_div_lt_one_div_of_lt (pos_of_mem hp) (lt_add_of_pos_right _ hu))
  by_contra! h
  have hd := sub_pos.mpr (hh.trans_le h)
  obtain ⟨k, hk⟩ := (hf.lift hc hd).lower
  have heq : f + quad a = (f + quad (a-(p.1+u)⁻¹)) + quad (p.1+u)⁻¹ := by
    funext x
    simp only [Pi.add_apply, quad_apply]
    ring
  rw [heq] at he
  have hbad := curvature_gt (f := f + quad (a-(p.1+u)⁻¹)) (t := (p.1+u)⁻¹) hk he
  change (p.1+u)⁻¹ < (p.1+u)⁻¹ at hbad
  exact (lt_irrefl _) hbad

theorem Subquadratic.cofinal (hf : Subquadratic f) (hc : Continuous f)
    {p : Point} (hp : p ∈ region (f + quad a)) :
    ∃ r, IsParabola r ∧ f ≤ r ∧ p ∈ region (r + quad a) := by
  obtain ⟨u, hu, he⟩ := earlier hp
  obtain ⟨r, hr, hsplit⟩ := split_parabola (hf.curvature hc he) p.2.1 (p.2.2-u)
  have hh : cover (p.1 + u, p.2.1, p.2.2-u) = r + quad a :=
    (cover_eq _).trans hsplit
  refine ⟨r, hr, ?_, ?_⟩
  · have hb := le_cover he
    rw [hh] at hb
    exact fun y => le_of_add_le_add_right (a := quad a y) (hb y)
  · rw [← hh]
    exact future_subset _ (mem_future_earlier (pos_of_mem hp) hu)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem System.move_unbounded (S : System H) (hf : Subquadratic f) (hc : Continuous f)
    (ha : 0 < a) :
    conjugate (S.flow (quad a) 1) (S.net.cut f) = S.net.cut (f+quad a) := by
  have hq : IsParabola (quad a) := ⟨_, _, _, ha, rfl⟩
  apply le_antisymm
  · rw [add_comm]
    exact S.move_le hq.allowed _
  · apply S.net.generate _ _ (isOpen_region _)
    intro p hp
    obtain ⟨r, hr, hfr, hpr⟩ := hf.cofinal hc hp
    refine ⟨_, isOpen_region _, hpr, ?_⟩
    change S.net.cut (r+quad a) ≤ _
    rw [← S.parabolic_pair hq hr]
    exact conjugate_mono _ (S.net.cut_anti hfr)

theorem System.cut_unbounded (S : System H) (hf : Subquadratic f) (hc : Continuous f)
    (ha : 0 < a) :
    S.net.cut f = conjugate ((S.flow (quad a) 1)⁻¹ * S.flow (f+quad a) 1)
      (S.net.cut 0) := by
  rw [conjugate_mul, (S.path (hf.lift hc ha)).move,
    ← S.move_unbounded hf hc ha, conjugate_inv]

end UniqueCFT.Geometry.Wedge
end
