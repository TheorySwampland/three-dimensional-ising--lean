module

public import UniqueCFT.Analysis.Rigidity.Ward.Contact
import Mathlib.Tactic.Abel

/-! For the moving inner boundary the linear term gives the
conjugate flux. The only possible quadratic resonance is excluded
by the parity of its contracted short-distance channel. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter Set
open Profile (Config place Cutoff)

variable {ι α E V : Type*} [DecidableEq ι] [Fintype α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {W : α → Type*} [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)]
    [∀ j, CompleteSpace (W j)] {a : α} {Z : ∀ j, Position → W j}
    {L : ∀ j, Config ι → W j →L[ℝ] V}
    {χ : Position → ℝ} {R : ℝ} {T : Set (Config ι)}
    {w : E} {K : Kernel (Option ι) E V} {G : Kernel ι E V} {J : ℝ → E →L[ℝ] E}
    {D S : E →L[ℝ] E} {v : ι → E} {i : ι}

theorem LocalExpansion.contact (h : LocalExpansion T (nearby K w v i) L Z)
    (c : Channels a Z) (hT : IsCompact T) (hχ : Cutoff χ R) (hr : RadialTest χ)
    (hg : ∀ x ∈ T, Slots G x) (hj : Flux D J S)
    (he : ∀ x ∈ T, Traces χ J G x v i (part L Z a x))
    (ho : ∀ j, c.r*(c.r^3*c.q j) = 1 → ∀ x ∈ T, ∀ z,
      part L Z j x (-z) = part L Z j x z) :
    Contact T χ c.r D S J G K w v i := by
  refine ⟨h.jump c hχ he,fun Y => ?_⟩
  have hc : Continuous Y.scale := by unfold Velocity.scale dotProduct; fun_prop
  obtain ⟨B,hB⟩ := hT.exists_bound_of_continuousOn
    (hc.comp (Profile.continuous_place i)).continuousOn
  have h₁ := (h.principal c (ShellTest.normal hχ)).neg.smul
    (f := fun x => Y.scale (place x i)) (show 0 ≤ max B 0 from le_max_right _ _)
    (fun x hx => (hB x hx).trans (le_max_left _ _))
  have h₂ := h.odd c hχ hr Y ho
  refine (h₁.add h₂ c.ratio.1.le).eventuallyEq c.ratio.1.le ?_
  filter_upwards [h.ring c.ratio R] with n hn x hx
  have ha : shell (fun z => fderiv ℝ χ z (-z)) c.r (part L Z a) x n =
      G x (slot (twist D D S (logRadius c.r n)) v i) :=
    (he x hx).rate hχ ((L a x).continuous.comp_continuousOn (h.continuous a)) c.ratio.1
      (hg x hx) hj n
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.neg_apply,ha,boundary,
    annulusFlux_rewrite Y hχ hr (pow_pos c.ratio.1 n)]
  have hh := radial_split Y hχ (hn x hx) (c.r^n) (place x i)
  simp only [nearby] at hh
  rw [hh]
  simp only [shell,nearby,smul_sub,smul_neg]
  rw [smul_comm ((c.r^n)^3) (Y.scale _),smul_comm ((c.r^n)^3) (c.r^n)]
  abel

end UniqueCFT.Rigidity.Ward
end
