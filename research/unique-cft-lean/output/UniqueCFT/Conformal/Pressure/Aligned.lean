module

public import UniqueCFT.Conformal.Pressure.Side
public import UniqueCFT.Entropy.Pulse.RampChain
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith

/-!
# The same local profile in two exterior frames

A horizontal shift is the only change in a pointwise difference of
heights after a common affine motion. Consequently the two measured
errors use the same horizontal integral, even for affine tails with
different slopes in the two placements.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse.Layer.Ramp PulseWord.Algebra
open MeasureTheory Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : UniqueCFT.Modular.Inclusion.Ground H} {ι κ : Type*} [Preorder ι] [Preorder κ]
    {r : RailFamily G.vacuum ι} {s : RailFamily G.vacuum κ}
    {a : Placement r} {b : Placement s} {i j : ι}
    {u t c γ C ε : ℝ} {p w : Profile}

structure AlignedPair (G : UniqueCFT.Modular.Inclusion.Ground H) {r : RailFamily G.vacuum ι}
    (a : Placement r) (i j : ι) (u t γ C : ℝ) (p w : Profile) where
  side : Bool
  pivot : ι
  first : pivot ≤ i
  last : pivot ≤ j
  unchanged_first : r.moving (!side) pivot = r.moving (!side) i
  unchanged_last : r.moving (!side) pivot = r.moving (!side) j
  frame : FeeFrame G.vacuum
  origin : ℝ
  old : Profile
  new : Profile
  roof : Profile
  old_cut : frame.map (r.moving side i) = oppositeCut G.net old
  new_cut : frame.map (r.moving side j) = oppositeCut G.net new
  low_cut : frame.map (r.moving side pivot) = oppositeCut G.net (fun x => min (old x) (new x))
  old_cont : Continuous old
  new_cont : Continuous new
  old_gap : Direction (roof-old)
  new_gap : Direction (roof-new)
  shift : ∀ x, old x - new x = p (x+origin) - w (x+origin)
  density : PatchDensity G (frame.map (join (r.fixed side pivot) (join a.left a.right)))
    roof (Icc (u-γ-origin) (t+γ-origin)) C

theorem AlignedPair.near (e : AlignedPair G a i j u t γ C p w)
    (v : Vacuum G.vacuum) (hw : Band u t c γ p w) (he : 0 < ε)
    (ht : C * (∫ x, |p x-w x|) < ε) : a.Near i j ε := by
  refine PatchDensity.near v a e.side e.frame e.first e.last e.unchanged_first e.unchanged_last
    e.density e.old_cut e.new_cut e.low_cut isCompact_Icc e.old_cont e.new_cont
    e.old_gap e.new_gap ?_ he ?_
  · intro x hx
    have hs : x + e.origin ∈ Icc (u-γ) (t+γ) := by
      by_contra hn
      have h := e.shift x
      rw [hw.agree _ hn,sub_self] at h
      exact hx (sub_eq_zero.mp h)
    exact ⟨by linarith only [hs.1],by linarith only [hs.2]⟩
  · simp only [e.shift]
    rwa [integral_add_right_eq_self (fun x => |p x-w x|) e.origin]

open Geometry.Pulse.Layer

variable [TopologicalSpace.SeparableSpace H]
    {L M δ : ℝ} {f g : ℝ → ℝ} {read : (ℝ → ℝ) → ι × κ}

theorem aligned_alterations (v : Vacuum G.vacuum)
    (d : Data L u t c M f) (e : Data L u t c M g)
    (he : ∀ x, x ∉ Ioo u t → f x = g x)
    (hγ : 0 < γ) (hδ : 0 < δ) (hc : 0 ≤ C)
    (step : ∀ β, 0 < β → β ≤ δ → ∀ p, p = f ∨ p = g →
      ∀ w z, Band u t c γ p w → Band u t c γ p z → Single L β w z →
        Nonempty (PairedOpening a b (read w) (read z)))
    (sides : ∀ p, p = f ∨ p = g → ∀ w, Band u t c γ p w →
      Nonempty (AlignedPair G a (read p).1 (read w).1 u t γ C p w) ∧
      Nonempty (AlignedPair G b (read p).2 (read w).2 u t γ C p w)) :
    LocalAlterations a b (read f) (read g) := by
  apply LocalAlterations.of_ramps v d e he hγ hδ hc step
  intro p hp w hw ε hε ht
  obtain ⟨⟨ha⟩,⟨hb⟩⟩ := sides p hp w hw
  exact ⟨ha.near v hw hε ht,hb.near v hw hε ht⟩

end UniqueCFT.Entropy.Pressure
end
