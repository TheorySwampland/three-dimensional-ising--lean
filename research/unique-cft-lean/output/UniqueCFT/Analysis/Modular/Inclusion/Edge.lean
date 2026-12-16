module

public import UniqueCFT.Analysis.Modular.Inclusion.Smoothing

/-!
# Boundary values for the relative modular motion

N is the smaller real subspace. The identity intertwines its Tomita
graph with that of M. This gives a second unitary boundary value even
though neither individual modular group is bounded at imaginary time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Borchers
open scoped Real InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}

omit [CompleteSpace E] in
theorem graph_le (h : N.toClosedSubmodule ≤ M.toClosedSubmodule)
    {x y : E} (g : Graph N x y) : Graph M x y := by
  refine ⟨h g.1, ?_⟩
  obtain ⟨z, hz, he⟩ := mem_mulI_iff.mp g.2
  exact mem_mulI_iff.mpr ⟨z,h hz,he⟩

theorem top_graph (N : StandardSubspace E) (n : ℕ) (t : ℝ) (x : E) :
    Graph N (smooth N.symplComp n (t + π * I) x) (polar N (smooth N.symplComp n t x)) := by
  have h := (smooth_graph N.symplComp n t x).polar_pair.swap
  rw [StandardSubspace.symplComp_symplComp_eq, polar_twice, polar_complement] at h
  exact h

theorem motion_inner (N : StandardSubspace E) (s : ℝ) (x y : E) :
    ⟪motion N s x,y⟫_ℂ = ⟪x,motion N (-s) y⟫_ℂ := by
  have he := (motion N s).inner_map_map x (motion N (-s) y)
  rwa [← motion_add, add_neg_cancel, motion_zero] at he

theorem polar_inner (N : StandardSubspace E) (x y : E) :
    ⟪polar N x,y⟫_ℂ = ⟪polar N y,x⟫_ℂ := by
  have he : ⟪polar N x,polar N (polar N y)⟫_ℂ = ⟪polar N y,x⟫_ℂ :=
    conjugation_inner N x (polar N y)
  rwa [polar_twice] at he

theorem two_polar (M N : StandardSubspace E) (x y : E) :
    ⟪polar M (polar N x),y⟫_ℂ = ⟪x,polar N (polar M y)⟫_ℂ := by
  have he : ⟪polar N (polar N (polar M y)),polar N x⟫_ℂ =
      ⟪x,polar N (polar M y)⟫_ℂ := conjugation_inner N _ _
  rw [polar_inner]
  rwa [polar_twice] at he

theorem low_inner (N : StandardSubspace E) (n : ℕ) (x y : E) :
    ⟪low N n x,y⟫_ℂ = ⟪x,low N n y⟫_ℂ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (low_adjoint N n)).apply_clm _ _

variable (M N)

/-- The uncut real boundary, in signed time w = −log(1−ζ). -/
def bottom (s : ℝ) (x : E) := motion N (-s) (motion M s x)

def upper (s : ℝ) (x : E) := polar N (bottom M N s (polar M x))

def relative (n : ℕ) (z : ℂ) : E →L[ℂ] E :=
  star (smooth N.symplComp n (-conj z)) * smooth M n z

theorem relative_diff (n : ℕ) : Differentiable ℂ (relative M N n) :=
  (smooth_adjoint N.symplComp n).mul (smooth_differentiable M n)

theorem relative_bound (n : ℕ) : ∃ C, ∀ z ∈ strip, ‖relative M N n z‖ ≤ C := by
  obtain ⟨A,hA,ha⟩ := smooth_bound N.symplComp n
  obtain ⟨B,_,hb⟩ := smooth_bound M n
  refine ⟨A*B, fun z hz => (norm_mul_le _ _).trans ?_⟩
  rw [norm_star]
  have hw : -conj z ∈ strip := by
    change 0 ≤ (-conj z).im ∧ (-conj z).im ≤ π
    simpa only [neg_im, conj_im, neg_neg] using! hz
  exact mul_le_mul (ha _ hw) (hb _ hz) (norm_nonneg _) hA

theorem relative_bottom (n : ℕ) (t : ℝ) (x : E) :
    relative M N n t x = low N.symplComp n (bottom M N t (low M n x)) := by
  apply ext_inner_left ℂ
  intro y
  rw [relative, conj_ofReal, ← ofReal_neg, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, smooth_real, smooth_real, motion_complement,
    neg_neg, motion_inner, low_inner]
  rfl

variable {M N}

theorem relative_upper (h : N.toClosedSubmodule ≤ M.toClosedSubmodule)
    (n : ℕ) (t : ℝ) (x : E) :
    relative M N n (t + π * I) x = low N.symplComp n (upper M N t (low M n x)) := by
  apply ext_inner_left ℂ
  intro y
  have he : -conj (t + π * I) = (-t : ℝ) + (π : ℂ) * I := by simp [add_comm]
  rw [relative, he, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  have hh := (graph_le h (top_graph N n (-t) y)).inner_polar (smooth_graph M n t x)
  rw [polar_twice] at hh
  rw [hh, smooth_real, smooth_real, motion_complement, neg_neg, two_polar,
    polar_motion M, motion_inner, low_inner, ← polar_motion N]
  rfl

end UniqueCFT.Modular.Inclusion
end
