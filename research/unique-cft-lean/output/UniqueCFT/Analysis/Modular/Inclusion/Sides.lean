module

public import UniqueCFT.Analysis.Modular.Inclusion.Extension
public import UniqueCFT.Analysis.Modular.Inclusion.Change
public import UniqueCFT.Analysis.Modular.Borchers.Puncture

/-!
# The two invariant sides after changing the strip variable

The half-sided hypothesis is used only for the lower segment before
the puncture and its dual upper boundary. The lower segment after the
puncture follows from inclusion and the two modular conjugations.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Complex Borchers ClosedSubmodule
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : StandardSubspace E}

/-- The outer positive modular motion preserves the inner real space. -/
def HalfSided (M N : StandardSubspace E) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x ∈ N.toClosedSubmodule, motion M t x ∈ N.toClosedSubmodule

def V (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (z : ℂ) :=
  W hin (changeTime z)

theorem V_family (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) :
    Family (V hin) punctured where
  hol x := ((W_family hin).hol x).comp
    (fun _ hz => (change_diff (interior_le hz)).differentiableWithinAt)
    (fun _ hz => change_open hz)
  cont x := ((W_family hin).cont x).comp
    (fun _ hz => (change_diff hz).continuousAt.continuousWithinAt)
    (fun _ hz => change_closed (punctured_le hz))
  bound _ hz x := (W_family hin).bound _ (change_closed (punctured_le hz)) x

theorem motion_dual {x : E} (hx : x ∈ N.toClosedSubmodule.symplComp) (t : ℝ) :
    motion N t x ∈ N.toClosedSubmodule.symplComp := by
  apply mem_symplComp_iff.mpr
  intro y hy
  rw [← neg_neg t, ← motion_inner]
  exact mem_symplComp_iff.mp hx _ (motion_mem hy _)

theorem upper_mem (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (t : ℝ)
    {x : E} (hx : x ∈ N.toClosedSubmodule) : upper M N t x ∈ N.toClosedSubmodule := by
  have hm : motion M t (polar M x) ∈ M.toClosedSubmodule.symplComp :=
    motion_dual (polar_mem (hin hx)) _
  have hn : motion M t (polar M x) ∈ N.toClosedSubmodule.symplComp :=
    mem_symplComp_iff.mpr fun _ hy => mem_symplComp_iff.mp hm _ (hin hy)
  have he := motion_dual hn (-t)
  exact polar_mem_iff.mp (by rw [upper, polar_twice]; exact he)

theorem lower_side (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)
    (t : ℝ) (ht : t ≠ 0) (x : E) (hx : x ∈ N.toClosedSubmodule) :
    V hin t x ∈ N.toClosedSubmodule := by
  rcases lt_or_gt_of_ne ht with hl | hr
  · have hp : 0 < 1 - Real.exp t := sub_pos.mpr (Real.exp_lt_one_iff.mpr hl)
    have hn := Real.log_nonpos hp.le (sub_le_self 1 (Real.exp_pos t).le)
    rw [V, change_lower hl, W_bottom, bottom]
    exact motion_mem (hs _ (neg_nonneg.mpr hn) x hx) _
  · rw [V, change_right hr, W_upper]
    exact upper_mem hin _ hx

theorem upper_side (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N)
    (t : ℝ) (x : E) (hx : x ∈ N.toClosedSubmodule.symplComp) :
    V hin (t + π * I) x ∈ N.toClosedSubmodule.symplComp := by
  have hp := Real.log_nonneg (le_add_of_nonneg_right (Real.exp_pos t).le)
  rw [V, change_top, W_bottom, bottom]
  apply motion_dual
  apply mem_symplComp_iff.mpr
  intro y hy
  rw [← motion_inner]
  exact mem_symplComp_iff.mp hx _ (hs _ hp y hy)

theorem sides (hin : N.toClosedSubmodule ≤ M.toClosedSubmodule) (hs : HalfSided M N) :
    Borchers.Sides N (V hin) :=
  ⟨lower_side hin hs, upper_side hin hs⟩

end UniqueCFT.Modular.Inclusion
end
