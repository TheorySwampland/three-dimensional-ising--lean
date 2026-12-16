module

public import UniqueCFT.Conformal.ObservationBoundReport

/-! A common finite-dimensional experiment for the reference observation
and the two deformations. The site profiles can subsequently be enlarged
by masks or by extra observation directions without changing their Gram
entries. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling
open scoped Topology RealInnerProductSpace

/-- Reference, positive and negative parameters, in this order. -/
def signedStep (h : ℝ) : Fin 3 → ℝ := ![0, h, -h]

/-- A common compact observation domain and a radius containing all
three images and both transported test supports. -/
structure RegularObservation (D : Set (Point 2)) (Δ : ℝ) (f : RealTest) (R h : ℝ) : Prop where
  radius : 0 < R
  plus : RegularStep Δ f R h
  minus : RegularStep Δ f R (-h)
  regular : ∀ j x, x ∈ D → 0 < specialDenom (timeParameter (signedStep h j)) x
  image : ∀ j x, x ∈ D → ‖specialMap (timeParameter (signedStep h j)) x‖ ≤ R

variable {D : Set (Point 2)} {a Δ N R h : ℝ} {f : RealTest} {dose : Point 2 → ℝ}

/-- Compactness gives uniform geometric conditions before the choice of
microscopic mesh and of any finite set of spin patterns. -/
theorem eventually_regularObservation (Δ : ℝ) (hD : IsCompact D)
    (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ h in 𝓝 (0 : ℝ), RegularObservation D Δ f R h := by
  obtain ⟨r, hr, htest⟩ := eventually_regularStep Δ hf
  obtain ⟨A, _, hmap⟩ := eventually_regular_image hD
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg
  have hz := hmap.self_of_nhds
  have hr' : 0 < max r A := hr.trans_le (le_max_left _ _)
  refine ⟨max r A, hr', ?_⟩
  filter_upwards [htest, hmap, hn.eventually hmap] with t ht hp hm
  have hreg (j : Fin 3) (x) (hx : x ∈ D) :
      0 < specialDenom (timeParameter (signedStep t j)) x ∧
        ‖specialMap (timeParameter (signedStep t j)) x‖ ≤ A := by
    fin_cases j
    · exact hz x hx
    · exact hp x hx
    · exact hm x hx
  exact ⟨hr', ⟨fun x hx => (ht.1.inside x hx).trans (le_max_left _ _), ht.1.transfer⟩,
    ⟨fun x hx => (ht.2.inside x hx).trans (le_max_left _ _), ht.2.transfer⟩,
    fun j x hx => (hreg j x hx).1, fun j x hx => (hreg j x hx).2.trans (le_max_right _ _)⟩

namespace RegularObservation

variable (hr : RegularObservation D Δ f R h) (hd : CompactDose D dose)
    (ν : CriticalState) (p : NormalizationTest) (P : Grid a) (S : Finset Site)

/-- All three signal families and the one common observation test. -/
def family (N : ℝ) :
    SpatialFamily (volume : Measure (Point 2)) (Option (Fin 3 × ↥S)) where
  profile
    | none => testProfile Δ N f
    | some (j, z) => siteProfile ν p P dose Δ (signedStep h j) z.val
  mem
    | none => testProfile_memLp Δ N f
    | some (j, z) => siteProfile_memLp ν p P z.val (hd.weighted Δ (hr.regular j))

/-- Vector coefficient of one site in any of the three observations. -/
def siteVector (N : ℝ) (j : Fin 3) (z : ↥S) : (hr.family hd ν p P S N).span :=
  (hr.family hd ν p P S N).vector (some (j, z))

/-- The test direction is identical for all three observations. -/
def testVector (N : ℝ) : (hr.family hd ν p P S N).span :=
  (hr.family hd ν p P S N).vector none

theorem signalVectors (N : ℝ) (j : Fin 3) :
    SignalVectors ν p P dose Δ (signedStep h j) (hr.family hd ν p P S N).span.subtypeₗᵢ
      (hr.siteVector hd ν p P S N j) :=
  fun z => (hr.family hd ν p P S N).vector_ae (some (j, z))

theorem testVector_spec (N : ℝ) :
    TestVector Δ N f (hr.family hd ν p P S N).span.subtypeₗᵢ (hr.testVector hd ν p P S N) :=
  (hr.family hd ν p P S N).vector_ae none

theorem orthogonal (N : ℝ) (j : Fin 3) :
    Signal.Orthogonal (hr.siteVector hd ν p P S N j) :=
  (hr.signalVectors hd ν p P S N j).orthogonal

include hr hd in
/-- The finite pattern includes every spin read by every deformed profile
on the dose support, including cells touching its outer boundary. -/
theorem covers (hS : P.Cover R S) (j : Fin 3) (x : Point 2) (hx : dose x ≠ 0) :
    P.site (specialMap (timeParameter (signedStep h j)) x) ∈ S :=
  hS _ (hr.image j x (Classical.byContradiction fun hn => hx (hd.outside x hn)))

end RegularObservation
end UniqueCFT.Observation.Spin
end
