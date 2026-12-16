module

public import UniqueCFT.Conformal.Pressure.Turn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite window opposite a long rail

A bounded open window on the positive side of the null plane fits
under a compact change of any bounded continuous cut. The auxiliary
profile is the minimum of the given one and a translated absolute
value. In particular, the apertures of the auxiliary windows need
not be chosen uniformly over the exhaustion.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra UniqueCFT.Modular.Inclusion Set
open Filter
open scoped ENNReal

variable {M : ℝ} {g : Profile} {O : Set Point}

/-- The window can approach the null plane. No positive lower bound
on the null coordinate is used. -/
structure WindowBounds (O : Set Point) (M : ℝ) : Prop where
  pos : ∀ p ∈ O, 0 < p.1
  depth : ∀ p ∈ O, p.1 ≤ M
  horizontal : ∀ p ∈ O, |p.2.1| ≤ M
  floor : ∀ p ∈ O, -M ≤ p.2.2

def lowered (g : Profile) (M : ℝ) : Profile := fun y => min (g y) (|y| - 3*M)

theorem WindowBounds.under (h : WindowBounds O M) (ho : IsOpen O) (g : Profile) :
    O ⊆ region (lowered g M) := by
  apply interior_maximal _ ho
  intro p hp
  have hq := h.pos p hp
  refine ⟨hq,?_⟩
  intro y
  refine (min_le_right _ _).trans ?_
  have h₁ : |y| ≤ |p.2.1| + |p.2.1-y| := by
    simpa only [sub_sub_cancel] using abs_sub p.2.1 (p.2.1-y)
  have h₂ : |p.2.1-y| - p.1 ≤ (p.2.1-y)^2 / p.1 := by
    rw [le_div_iff₀ hq]
    have he := sq_nonneg (|p.2.1-y| - p.1)
    nlinarith only [he, sq_abs (p.2.1-y), sq_nonneg p.1, sq_nonneg (p.2.1-y)]
  rw [cover]
  linarith only [h₁,h₂,h.depth p hp,h.horizontal p hp,h.floor p hp]

theorem lowered_change (hg : Continuous g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) (M : ℝ) :
    CompactChange (lowered g M) g univ := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨hg.min (continuous_id.abs.sub continuous_const),hg,
    fun x => min_le_left _ _,Icc (-(C+3*M)) (C+3*M),isCompact_Icc,subset_univ _,?_⟩
  intro x hx
  apply abs_le.mp
  by_contra! he
  have hh := (le_abs_self _).trans (hC x)
  exact hx (min_eq_left (by linarith only [he,hh]))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {D : CutData K.system}
    {X Z : VonNeumannAlgebra H} {a L : ℝ}

/-- This refers only to the fixed positive-side window and its own
commutant. The moving upper algebra does not enter the separated input. -/
def SeparatedWindow (G : Ground H) (Z : VonNeumannAlgebra H) : Prop :=
  ∃ (O : Set Point) (M : ℝ), IsOpen O ∧ WindowBounds O M ∧
    FiniteInfo G.vacuum (G.net.alg O).commutant Z

theorem SeparatedWindow.auxiliary (w : SeparatedWindow G Z)
    (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hg : Continuous g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hr : ∀ x, LocalRoom G X g x) :
    ∃ A : VonNeumannAlgebra H, A ≤ oppositeCut G.net g ∧
      FiniteInfo G.vacuum A Z ∧ chargeAt G.vacuum A (oppositeCut G.net g) X ≠ ⊤ := by
  obtain ⟨O,M,ho,hb',he⟩ := w
  have hc := lowered_change hg hb M
  have hi : oppositeCut G.net (lowered g M) ≤ (G.net.alg O).commutant :=
    (G.locality.opposite_le _).trans (anti (G.net.mono (hb'.under ho g)))
  exact ⟨_,oppositeCut_mono _ hc.le,he.mono hΩ hi le_rfl,
    hc.finite K hΩ (MixedCut.of_cutData D hΩ) (fun x _ => hr x)⟩

/-- The remaining hypotheses concern genuine apertures and separated
plane windows, with no charges or mixed equalities on unbounded rails. -/
structure WindowRoom (D : CutData K.system) (a L : ℝ) : Prop extends RailRoom D a L where
  plain : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∀ x, LocalRoom G
    (G.net.alg i.val.lower) j.val.g x
  boxes : ∀ i : Rails.GuardedPair a L, ∀ᶠ n in atTop,
    SeparatedWindow G (truncateRail (G.net.alg i.val.lower) (G.net.alg (Geometry.Pulse.remote a n)))

namespace WindowRoom

theorem window (d : WindowRoom D a L) (hΩ : ‖G.vacuum‖ = 1)
    {i j : Rails.GuardedPair a L} (e : i ≤ j) :
    ∀ᶠ n in atTop, ∃ A : VonNeumannAlgebra H, A ≤ G.net.alg j.val.upper ∧
      FiniteInfo G.vacuum A (truncateRail (G.net.alg i.val.lower)
        (G.net.alg (Geometry.Pulse.remote a n))) ∧
      chargeAt G.vacuum A (G.net.alg j.val.upper) (G.net.alg i.val.lower) ≠ ⊤ :=
  (d.boxes i).mono fun _ hw => hw.auxiliary D hΩ j.val.g_cont j.val.bounded_g (d.plain e)

theorem windows (d : WindowRoom D a L) (hΩ : ‖G.vacuum‖ = 1)
    {R : ℝ} (V : Pulse.RailMotion G.net G.vacuum R) (t : Pulse.RailTests G.net a L)
    (he : ∀ {i j : Rails.GuardedPair a L}, i ≤ j → ∃ T, Apart T (G.net.alg j.val.upper) ∧
      join T (G.net.alg j.val.upper) = (G.net.alg i.val.lower).commutant) :
    RailWindows G.vacuum (t.data G.locality) (fun n => G.net.alg (Geometry.Pulse.remote a n)) :=
  t.windows G.locality G.cyclic he (d.once_turn hΩ V) (d.window hΩ)
    (d.upper_finite hΩ (MixedCut.of_cutData D hΩ)) (d.lower_turn hΩ V)

end WindowRoom
end UniqueCFT.Entropy.Pressure
end
