module

public import UniqueCFT.Conformal.ObservationBoundWindow
public import UniqueCFT.Observation.MaskSpaceGrid

/-! A finite-dimensional report containing the physical test and the
three full signal families, closed under the finite observation masks.
Additional windows and local models can be included before this closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s)

theorem N_pos : 0 < G.N := by exact_mod_cast G.mesh ▸ s.N_pos

/-- The microscopic all-even sampler on the aligned sequence. -/
def sampler (n : ℕ) : Grid (G.m n : ℝ)⁻¹ := evenGrid (G.positive n)

/-- The physical dose on the observation layers. -/
def dose := layerDose G.N G.K Δ

theorem compactDose : CompactDose (Metric.closedBall 0 s.L) G.dose := by
  rw [← G.radius]
  exact compact_layerDose G.N G.K Δ

/-- The three signals and their common test before adjoining masks. -/
def baseFamily (n : ℕ) :
    SpatialFamily (volume : Measure (Point 2)) (Option (Fin 3 × ↥(G.sites n))) :=
  G.regular.family G.compactDose ν p (G.sampler n) (G.sites n) s.N

/-- A common report space for the observation grid and all switches,
allowing arbitrary further finite-dimensional enlargements. -/
structure Report where
  I : ℕ → Type
  [finite : ∀ n, Finite (I n)]
  family : ∀ n, SpatialFamily (volume : Measure (Point 2)) (I n)
  contains : ∀ n, (G.baseFamily n).span ≤ (family n).span
  stable : ∀ n (S : Finset ↥(grid G.N G.K)),
    StableMask (family n).span ((gridMask G.N G.M G.K).region S)

attribute [instance] Report.finite

/-- Adjoin all deterministic masks to a family already containing the
physical signals. -/
def close {J : ℕ → Type} [∀ n, Finite (J n)]
    (F : ∀ n, SpatialFamily (volume : Measure (Point 2)) (J n))
    (hF : ∀ n, (G.baseFamily n).span ≤ (F n).span) : G.Report where
  I n := Option (Finset ↥(grid G.N G.K)) × J n
  family n := gridFamily (F n) G.N G.M G.K
  contains n := (hF n).trans ((F n).span_le_masked _ _)
  stable n := gridFamily_stable (F n) G.N_pos G.M

/-- The smallest report constructed here uses just the physical profiles
and all their visible parts. -/
def basic : G.Report := G.close G.baseFamily (fun _ => le_rfl)

namespace Report

variable {G : AlignedGrid ν p μ Δ f s} (e : G.Report)

/-- Inclusion preserves the underlying L² functions. -/
def includeBase (n : ℕ) : (G.baseFamily n).span →ₗᵢ[ℝ] (e.family n).span where
  toLinearMap := Submodule.inclusion (e.contains n)
  norm_map' _ := rfl

def site (n : ℕ) (j : Fin 3) (z : ↥(G.sites n)) : (e.family n).span :=
  e.includeBase n ((G.baseFamily n).vector (some (j, z)))

def test (n : ℕ) : (e.family n).span :=
  e.includeBase n ((G.baseFamily n).vector none)

theorem signalVectors (n : ℕ) (j : Fin 3) :
    SignalVectors ν p (G.sampler n) G.dose Δ (signedStep s.h j)
      (e.family n).span.subtypeₗᵢ (e.site n j) :=
  fun z => (G.baseFamily n).vector_ae (some (j, z))

theorem testVector (n : ℕ) :
    TestVector Δ s.N f (e.family n).span.subtypeₗᵢ (e.test n) :=
  (G.baseFamily n).vector_ae none

theorem orthogonal (n : ℕ) (j : Fin 3) : Signal.Orthogonal (e.site n j) :=
  (e.signalVectors n j).orthogonal

theorem test_norm_sq (n : ℕ) : ‖e.test n‖ ^ 2 = s.N ^ (2 * Δ - 3) * testVariance f :=
  (e.testVector n).norm_sq s.N_pos

theorem site_test_inner (n : ℕ) (j : Fin 3)
    (hr : RegularStep Δ f (3 * s.L) (signedStep s.h j)) (z : ↥(G.sites n)) :
    ⟪e.site n j z, e.test n⟫ = cellWeight ν p (G.sampler n) (3 * s.L)
      (timePullback Δ f (signedStep s.h j)) z.val :=
  (e.signalVectors n j).inner (e.testVector n) s.N_pos hr G.core z

end Report
end UniqueCFT.Observation.Spin.AlignedGrid
end
