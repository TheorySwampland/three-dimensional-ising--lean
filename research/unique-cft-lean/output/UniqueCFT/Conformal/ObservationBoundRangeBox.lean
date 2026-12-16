module

public import UniqueCFT.Conformal.ObservationBoundBox
public import UniqueCFT.Conformal.ObservationBoundSignalAligned
public import UniqueCFT.Lattice.Overlap.Field

/-!
View an observation array on the full ambient box. The extension by zero
preserves its signal, orthogonality, and every physical profile identity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius axialCorrelation)

open Overlap
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {S : Finset Site}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : E →ₗᵢ[ℝ] ProfileSpace} {v : ↥S → E}
    {D : Finset Site} {u : Point 2 → ℝ} {a Δ h : ℝ} {P : Grid a}


/-- Coordinates in the finite ambient set outside the original list are silent. -/
def boxArray (D : Finset Site) (v : ↥S → E) (i : ↥D) : E :=
  extendDirection v i.val

theorem orthogonal_boxArray (D : Finset Site) (hv : Signal.Orthogonal v) :
    Signal.Orthogonal (boxArray D v) := by
  intro i j hij
  by_cases hi : i.val ∈ S
  · by_cases hj : j.val ∈ S
    · simp only [boxArray, extendDirection, hi, hj, ↓reduceDIte]
      exact hv (fun he => hij (Subtype.ext (congrArg (fun x : ↥S => x.val) he)))
    · simp [boxArray, extendDirection, hj]
  · simp [boxArray, extendDirection, hi]

theorem linear_boxArray_eq (hd : S ⊆ D) (v : ↥S → E) (σ : ↥D → Bool) :
    Signal.linear (boxArray D v) (Gibbs.spin id) σ =
      Signal.linear v value (boxPattern hd σ) := by
  let e : ↥S → ↥D := fun i => ⟨i.val, hd i.property⟩
  symm
  unfold Signal.linear
  refine Finset.sum_of_injOn e (fun i _ j _ he => Subtype.ext (congrArg (fun x : ↥D => x.val) he))
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i _ hi
    have hs : i.val ∉ S := fun h => hi ⟨⟨i.val, h⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    simp [boxArray, extendDirection, hs]
  · intro i _
    have he : boxArray D v (e i) = v i := extendDirection_apply _ _
    rw [he]
    rfl

theorem SignalVectors.boxArray (hv : SignalVectors ν p P u Δ h L v)
    (hc : ∀ x, u x ≠ 0 → P.site (specialMap (timeParameter h) x) ∈ S)
    (D : Finset Site) :
    SignalVectors ν p P u Δ h L (Spin.boxArray D v) := by
  intro i
  by_cases hi : i.val ∈ S
  · rw [show Spin.boxArray D v i = v ⟨i.val, hi⟩ from extendDirection_apply v ⟨i.val, hi⟩]
    exact hv _
  · have he : Spin.boxArray D v i = 0 := by simp [Spin.boxArray, extendDirection, hi]
    rw [he, map_zero]
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Point 2))] with x hx
    rw [hx]
    by_cases hz : u x = 0
    · simp [siteProfile, hz]
    have hn : P.site (specialMap (timeParameter h) x) ≠ i.val :=
      fun h => hi (h ▸ hc x hz)
    simp [siteProfile, hn]

namespace AlignedGrid.Report

open Tiling

variable {μ : FieldLaw} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    (e : G.Report)

theorem boxArray_vectors (n : ℕ) (j : Fin 3) (D : Finset Site) :
    SignalVectors ν p (G.sampler n) G.dose Δ (signedStep s.h j)
      (e.family n).span.subtypeₗᵢ (boxArray D (e.site n j)) :=
  (e.signalVectors n j).boxArray
    (G.regular.covers G.compactDose (G.sampler n) _ (G.cover n) j) D

theorem boxArray_masked_vectors (n : ℕ) (A : Finset ↥(grid G.N G.K)) (j : Fin 3)
    (D : Finset Site) :
    SignalVectors ν p (G.sampler n) (((gridMask G.N G.M G.K).region A).indicator G.dose)
      Δ (signedStep s.h j) (e.family n).span.subtypeₗᵢ (boxArray D (e.maskedSite n A j)) := by
  apply ((e.signalVectors n j).mask (e.stable n A)).boxArray _ D
  intro x hx
  apply G.regular.covers G.compactDose (G.sampler n) _ (G.cover n) j
  exact fun hz => hx (Set.indicator_apply_eq_zero.mpr fun _ => hz)

end AlignedGrid.Report

end UniqueCFT.Observation.Spin
end
