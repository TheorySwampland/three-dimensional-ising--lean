module

public import UniqueCFT.Conformal.Pressure.Background
import Mathlib.Tactic.Positivity
public import UniqueCFT.Entropy.WordMotion

/-!
# The single flat platform used for a family of backgrounds

The cost of one enlarged plate determines a density. The physical
motion may depend on the fixed background and the perturbation.
No choice of a common motion for all backgrounds is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge PulseWord.Algebra UniqueCFT.Modular.Inclusion MeasureTheory Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {I : Set ℝ} {S : Set Point} {f b : Profile}

structure FlatBudget (G : Ground H) (I : Set ℝ) where
  test : VonNeumannAlgebra H
  large : VonNeumannAlgebra H
  inner : Profile
  outer : Profile
  width : ℝ
  height : ℝ
  positive : 0 < height
  cover : ∀ x ∈ I, height ≤ inner x
  window : ShiftWindow G.vacuum (oppositeCut G.net) test large inner outer width
  spatial : (spatialGain G.vacuum).test test
  finite : stepCost G.vacuum (oppositeCut G.net) large outer outer ≠ ⊤

namespace FlatBudget

variable (d : FlatBudget G I)

def rate :=
  2 * (stepCost G.vacuum (oppositeCut G.net) d.large d.outer d.outer).toReal /
    (d.width*d.height)

theorem rate_nonneg : 0 ≤ d.rate :=
  div_nonneg (mul_nonneg zero_le_two ENNReal.toReal_nonneg)
    (mul_nonneg d.window.width.le d.positive.le)

theorem le_inner (hf : ∀ x, f x ≠ 0 → x ∈ I) (hi : ∀ x, f x ≤ d.height) : f ≤ d.inner := by
  intro x
  by_cases hx : f x = 0
  · rw [hx]
    exact d.window.small.nonneg x
  · exact (hi x).trans (d.cover x (hf x hx))

theorem cut_apart (hf : ∀ x, f x ≠ 0 → x ∈ I) (hi : ∀ x, f x ≤ d.height) :
    Apart (oppositeCut G.net f) d.test := by
  have he : d.inner ≤ d.outer := by
    intro x
    simpa only [translateProfile, add_zero] using
      d.window.shift 0 ⟨le_rfl,d.window.width.le⟩ x
  exact d.window.apart.mono (oppositeCut_mono _
    (((d.le_inner hf hi).trans he).trans (le_add_of_nonneg_right d.window.large.nonneg)))
    d.window.subset

theorem bound (K : Kinematics G) (v : Vacuum G.vacuum) (h : MixedCut G)
    (hf : Direction f) (hc : HasCompactSupport f)
    (hi : ∀ x, f x ≠ 0 → x ∈ I) (hm : ∀ x, f x ≤ d.height) :
    chargeAt G.vacuum (oppositeCut G.net 0) (oppositeCut G.net f) d.test ≤
      ENNReal.ofReal (d.rate * ∫ x, f x) :=
  d.window.density (opposite_cost_of_mixed K v.unit h) v hf hc (d.le_inner hi hm)
    d.positive (fun x t ht hx =>
      (d.cover _ (hi (x+t) hx)).trans (d.window.shift t ht x)) d.finite

/-- The varied background is compared to the flat test only via
two rejoining equalities and a one-sided added-opening estimate.
The comparison can be made first on compact truncations. -/
def Covers (S : Set Point) (b : Profile) (f : Profile) : Prop :=
  Apart (oppositeCut G.net (b+f)) (G.net.alg S) ∧
    ∃ m : Motion H, m G.vacuum = G.vacuum ∧
      Nonempty (MovingUpper G.vacuum G.net S
        (oppositeCut G.net b) (oppositeCut G.net (b+f))
        (conjugate m (oppositeCut G.net 0)) (conjugate m (oppositeCut G.net f))
        (conjugate m d.test))

theorem localDensity (K : Kinematics G) (v : Vacuum G.vacuum) (h : MixedCut G)
    (a : Pulse.CompactTests G.net S) (hb : ∃ M, ∀ x, |b x| ≤ M)
    (he : ∀ f, Direction f → HasCompactSupport f → (∀ x, f x ≠ 0 → x ∈ I) →
      (∀ x, f x ≤ d.height) → d.Covers S b f) :
    LocalDensity G (G.net.alg S) b I d.rate where
  bounded := hb
  small := by
    refine ⟨d.height,d.positive,?_⟩
    intro f hf hc hi hm
    obtain ⟨ha,m,hv,⟨e⟩⟩ := he f hf hc hi hm
    have ht : (spatialGain G.vacuum).test (conjugate m d.test) := by
      simpa only [hv] using spatial_test_conjugate m d.spatial
    have hh := e.bound v a (oppositeCut_mono _ (le_add_of_nonneg_right hf.nonneg))
      ha (conjugate_mono m (oppositeCut_mono _ hf.nonneg)) ((d.cut_apart hi hm).conjugate m) ht
    rw [chargeAt_fixed m v.unit hv] at hh
    exact ⟨ha,hh.trans (d.bound K v h hf hc hi hm)⟩

end FlatBudget
end UniqueCFT.Entropy.Pressure
end
