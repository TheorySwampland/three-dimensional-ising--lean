module

public import UniqueCFT.Conformal.Pressure.Patch

/-!
# Finite prices for compact changes

The test can be enlarged independently near each point. The lower
profile need not have a uniform bound on its slope, and the upper
profile may vary between neighborhoods.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {X Y : VonNeumannAlgebra H} {b w : Profile}
    {I L : Set ℝ} {C x : ℝ}

theorem PatchDensity.test_mono (d : PatchDensity G Y b I C) (h : X ≤ Y) :
    PatchDensity G X b I C :=
  ⟨d.nonneg,fun hf hc hi hd =>
    (chargeAt_mono _ _ _ h).trans (d.bound hf hc hi hd)⟩

/-- A larger testing algebra and a higher background are available
on a neighborhood. No uniform parameters are required here. -/
def LocalRoom (G : Ground H) (X : VonNeumannAlgebra H) (b : Profile) (x : ℝ) : Prop :=
  ∃ (Y : VonNeumannAlgebra H) (g : Profile) (I : Set ℝ) (C : ℝ),
    X ≤ Y ∧ IsOpen I ∧ x ∈ I ∧ LocalDensity G Y g I C ∧ Direction (g-b)

namespace LocalRoom

theorem apart (d : LocalRoom G X b x) : Apart (oppositeCut G.net b) X := by
  obtain ⟨Y,g,I,C,hY,_,_,h,he⟩ := d
  obtain ⟨ρ,hρ,hp⟩ := h.small
  have ha := (hp 0 Direction.zero HasCompactSupport.zero (fun _ hx => (hx rfl).elim)
    (fun _ => hρ.le)).1
  rw [add_zero] at ha
  exact ha.mono (oppositeCut_mono _ (sub_nonneg.mp he.nonneg)) hY

theorem patch (d : LocalRoom G X b x) (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)
    (h : MixedCut G) : ∃ I : Set ℝ, IsOpen I ∧ x ∈ I ∧ ∃ C, PatchDensity G X b I C := by
  obtain ⟨Y,g,I,C,hY,ho,hx,hg,he⟩ := d
  exact ⟨I,ho,hx,_,(hg.patch K hΩ h he).test_mono hY⟩

theorem cover (K : Kinematics G) (hΩ : ‖G.vacuum‖ = 1)
    (h : MixedCut G) (hc : IsCompact L) (d : ∀ x ∈ L, LocalRoom G X b x) :
    ∃ C, PatchDensity G X b L C := by
  rcases L.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · subst L
    exact ⟨0,PatchDensity.empty G X b⟩
  exact PatchDensity.of_cover hΩ (d x hx).apart hc (fun x hx => (d x hx).patch K hΩ h)

end LocalRoom

theorem PatchDensity.between (d : PatchDensity G X b I C) (hc : IsCompact I)
    (hw : Continuous w) (hb : Continuous b) (hwb : w ≤ b)
    (hs : ∀ x, w x ≠ b x → x ∈ I) :
    chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net b) X ≤
      ENNReal.ofReal (C * ∫ x, b x - w x) := by
  have hi : ∀ x, (b-w) x ≠ 0 → x ∈ I := fun x hx =>
    hs x (fun e => hx (sub_eq_zero.mpr e.symm))
  have ht : HasCompactSupport (b-w) :=
    HasCompactSupport.of_support_subset_isCompact hc (fun {x} hx => hi x hx)
  obtain ⟨M,hM⟩ := (hb.sub hw).bddAbove_range_of_hasCompactSupport ht
  have hf : Direction (b-w) :=
    ⟨sub_nonneg.mpr hwb,hb.sub hw,M,fun x => hM (mem_range_self x)⟩
  have he : w+(b-w) = b := add_sub_cancel _ _
  have hu := d.bound (w := w) hf ht hi (by rw [he,sub_self]; exact Direction.zero)
  rw [stepCost,he] at hu
  exact hu

/-- A compact change is stationary outside a compact subset of the
region where the pressure estimate is available. -/
structure CompactChange (w b : Profile) (I : Set ℝ) : Prop where
  lower : Continuous w
  upper : Continuous b
  le : w ≤ b
  support : ∃ L, IsCompact L ∧ L ⊆ I ∧ ∀ x, w x ≠ b x → x ∈ L

theorem CompactChange.bound (a : CompactChange w b I) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (h : MixedCut G) (d : ∀ x ∈ I, LocalRoom G X b x) :
    ∃ C : ℝ, 0 ≤ C ∧ chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net b) X ≤
      ENNReal.ofReal (C * ∫ x, b x - w x) := by
  obtain ⟨L,hL,hs,hi⟩ := a.support
  obtain ⟨C,hc⟩ := LocalRoom.cover K hΩ h hL (fun x hx => d x (hs hx))
  exact ⟨C,hc.nonneg,hc.between hL a.lower a.upper a.le hi⟩

theorem CompactChange.finite (a : CompactChange w b I) (K : Kinematics G)
    (hΩ : ‖G.vacuum‖ = 1) (h : MixedCut G) (d : ∀ x ∈ I, LocalRoom G X b x) :
    chargeAt G.vacuum (oppositeCut G.net w) (oppositeCut G.net b) X ≠ ⊤ := by
  obtain ⟨_,_,hc⟩ := a.bound K hΩ h d
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc

end UniqueCFT.Entropy.Pressure
end
