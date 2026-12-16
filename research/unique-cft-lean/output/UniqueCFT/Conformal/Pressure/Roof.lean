module

public import UniqueCFT.Conformal.Pressure.Aligned
import Mathlib.Tactic.Linarith

/-!
# A single pressure bound for every approximant of a fixed profile

Choose the higher reference profile once along the marked interval.
All stack levels agree with the target outside the collar and stay
below this reference inside it. Their varying Lipschitz constants
therefore do not enter the finite cover.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Geometry.Pulse Geometry.Pulse.Layer.Ramp
open PulseWord.Algebra UniqueCFT.Modular.Inclusion Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {X : VonNeumannAlgebra H} {I : Set ℝ}
    {f g p w : Geometry.Wedge.Profile} {c C C' γ u t o : ℝ}

structure SideRoof (G : Ground H) (X : VonNeumannAlgebra H)
    (f : Geometry.Wedge.Profile) (I : Set ℝ) (γ C : ℝ) where
  high : Geometry.Wedge.Profile
  continuous : Continuous high
  bounded : ∃ M : ℝ, ∀ x, |high x| ≤ M
  above : f ≤ high
  room : ∀ x ∈ I, f x + γ ≤ high x
  density : PatchDensity G X high I C

namespace SideRoof

theorem exists_of_room (D : CutData K.system) (hΩ : ‖G.vacuum‖ = 1)
    (hc : IsCompact I) (hg : Continuous g) (hb : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (he : f ≤ g) (hr : ∀ x ∈ I, f x + γ ≤ g x) (hd : ∀ x ∈ I, LocalRoom G X g x) :
    ∃ C, 0 ≤ C ∧ Nonempty (SideRoof G X f I γ C) := by
  obtain ⟨C,hC⟩ := LocalRoom.cover K hΩ (MixedCut.of_cutData D hΩ) hc hd
  exact ⟨C,hC.nonneg,⟨⟨g,hg,hb,he,hr,hC⟩⟩⟩

def enlarge (d : SideRoof G X f I γ C) (h : C ≤ C') : SideRoof G X f I γ C' :=
  { d with density := d.density.enlarge h }

theorem gap (d : SideRoof G X f I γ C) (hg : Continuous g)
    (hb : ∃ M : ℝ, ∀ x, |g x| ≤ M) (he : g ≤ d.high) : Direction (d.high-g) := by
  obtain ⟨M,hM⟩ := d.bounded
  obtain ⟨N,hN⟩ := hb
  refine ⟨sub_nonneg.mpr he,d.continuous.sub hg,M+N,?_⟩
  intro x
  change d.high x - g x ≤ _
  linarith only [(abs_le.mp (hM x)).2,(abs_le.mp (hN x)).1]

theorem moved_le (d : SideRoof G X f (Icc (u-γ-o) (t+γ-o)) γ C)
    (hw : Band u t c γ p w) (hs : ∀ x, f x - g x = p (x+o) - w (x+o)) :
    g ≤ d.high := by
  intro x
  by_cases hx : x+o ∈ Icc (u-γ) (t+γ)
  · have hi := d.room x ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
    linarith only [hi,hs x,hw.upper (x+o)]
  · have he := hs x
    rw [hw.agree _ hx,sub_self] at he
    exact (sub_eq_zero.mp he).symm.le.trans (d.above x)

variable {ι : Type*} [Preorder ι] {r : RailFamily G.vacuum ι}
    {a : Placement r} {i j k : ι}

def align (a : Placement r) (side : Bool) (m : FeeFrame G.vacuum)
    (h₁ : k ≤ i) (h₂ : k ≤ j)
    (e₁ : r.moving (!side) k = r.moving (!side) i)
    (e₂ : r.moving (!side) k = r.moving (!side) j)
    (d : SideRoof G (m.map (join (r.fixed side k) (join a.left a.right)))
      f (Icc (u-γ-o) (t+γ-o)) γ C)
    (hi : m.map (r.moving side i) = oppositeCut G.net f)
    (hj : m.map (r.moving side j) = oppositeCut G.net g)
    (hk : m.map (r.moving side k) = oppositeCut G.net (fun x => min (f x) (g x)))
    (hf : Continuous f) (hg : Continuous g)
    (hf' : ∃ M : ℝ, ∀ x, |f x| ≤ M) (hg' : ∃ M : ℝ, ∀ x, |g x| ≤ M)
    (hw : Band u t c γ p w) (hs : ∀ x, f x - g x = p (x+o) - w (x+o)) :
    AlignedPair G a i j u t γ C p w where
  side := side
  pivot := k
  first := h₁
  last := h₂
  unchanged_first := e₁
  unchanged_last := e₂
  frame := m
  origin := o
  old := f
  new := g
  roof := d.high
  old_cut := hi
  new_cut := hj
  low_cut := hk
  old_cont := hf
  new_cont := hg
  old_gap := d.gap hf hf' d.above
  new_gap := d.gap hg hg' (d.moved_le hw hs)
  shift := hs
  density := d.density

end SideRoof
end UniqueCFT.Entropy.Pressure
end
