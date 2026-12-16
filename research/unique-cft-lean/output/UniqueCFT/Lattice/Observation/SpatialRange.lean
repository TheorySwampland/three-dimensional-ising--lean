module

public import UniqueCFT.Lattice.Observation.Spatial

/-!
Visibility for spatial profiles is determined up to null sets. Cut along
the union of the active model cells. Keep exactly the input sites touching
this union. No smooth boundary, rectangular cells or common mesh is needed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open MeasureTheory ProbabilityTheory Filter Gaussian Overlap Mixture
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D I : Finset Site} {v : ↥D → E} {a : ↥I → E} {S P : Finset ↥D} {U : Finset ↥I}
    {ν : CriticalState} {s t ℓ d p : ℝ} {m : ↥D} {n : ℕ}
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- A pair of profiles has common support of positive measure. -/
def sharesSupport (μ : Measure X) (f g : X → ℝ) : Prop :=
  ¬ ∀ᵐ z ∂μ, f z = 0 ∨ g z = 0

/-- Spatial locality of the input cells touching nearby model cells. -/
def SpatialRange (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) (a : ↥I → E) (s t : ℝ) : Prop :=
  ∀ i j, (latticeRadius (j.val - i.val) : ℝ) ≤ s →
    ∀ k l, sharesSupport μ (L (v i)) (L (a k)) → sharesSupport μ (L (v j)) (L (a l)) →
      (latticeRadius (l.val - k.val) : ℝ) ≤ t

theorem sharesSupport_of_inner {x y : E} (h : ⟪x, y⟫ ≠ 0) :
    sharesSupport μ (L x) (L y) := by
  intro h₀
  apply h
  rw [← L.inner_map_map, L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h₀] with z hz
  rw [Real.inner_apply]
  exact mul_eq_zero.mpr hz

theorem SpatialRange.interactions {u : ℝ} (h : SpatialRange L v a s t) (hu : 2 * u ≤ s) :
    InteractionRange v a u t :=
  fun i j hij k l hik hjl => h i j (hij.trans hu) k l
    (sharesSupport_of_inner hik) (sharesSupport_of_inner hjl)

/-- Mask selected by a finite family of model cells. -/
def spatialMask (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) (S : Finset ↥D) : Set X :=
  ⋃ i ∈ S, Function.support (L (v i))

theorem spatialMask_measurable : MeasurableSet (spatialMask L v S) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ =>
    measurableSet_support (Lp.stronglyMeasurable _).measurable

theorem spatialMask_inside {i : ↥D} (hi : i ∈ S) :
    ∀ᵐ z ∂μ, z ∉ spatialMask L v S → L (v i) z = 0 :=
  Eventually.of_forall fun _ hz => by_contra fun h => hz (Set.mem_iUnion₂.mpr ⟨i, hi, h⟩)

theorem spatialMask_outside {y : E}
    (h : ∀ j ∈ S, ¬ sharesSupport μ (L (v j)) (L y)) :
    ∀ᵐ z ∂μ, z ∈ spatialMask L v S → L y z = 0 := by
  have hm : ∀ᵐ z ∂μ, ∀ j ∈ S, L (v j) z = 0 ∨ L y z = 0 :=
    S.eventually_all.mpr fun j hj => not_not.mp (h j hj)
  filter_upwards [hm] with z hz hmem
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp hmem
  exact (hz j hj).resolve_left hj'

/-- Input cells to retain when reading the local densities. -/
def spatialInputs (L : E →ₗᵢ[ℝ] Lp ℝ 2 μ) (v : ↥D → E) (a : ↥I → E)
    (S : Finset ↥D) : Finset ↥I :=
  Finset.univ.filter fun k => ∃ i ∈ S, sharesSupport μ (L (v i)) (L (a k))

theorem SpatialRange.active_diameter (h : SpatialRange L v a s t)
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ s)
    (k l : ↥(spatialInputs L v a S)) :
    (latticeRadius (l.val.val - k.val.val) : ℝ) ≤ t := by
  obtain ⟨i, hi, hi'⟩ := (Finset.mem_filter.mp k.property).2
  obtain ⟨j, hj, hj'⟩ := (Finset.mem_filter.mp l.property).2
  exact h i j (hdiam ⟨i, hi⟩ ⟨j, hj⟩) k.val l.val hi' hj'

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The local report criterion directly in spatial L² coordinates. -/
theorem LocalReport.of_spatialRange
    (hp : 1 ≤ 2 * p) (hs : 1 ≤ s) (ht : 1 ≤ t) (hℓ : 2 ≤ ℓ)
    (hv : SpatialCells L v) (ha : SpatialCells L a)
    (hvis : SpatialRange L v a (ℓ * s) (ℓ * t))
    (hdiam : ∀ i j : ↥S, (latticeRadius (j.val.val - i.val.val) : ℝ) ≤ ℓ * s)
    (hm : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ d / varianceScale ν s)
    (hi : ∀ k, ‖a k‖ ^ 2 ≤ d / varianceScale ν t)
    (hsep : ∀ i ∈ S, ∀ j ∈ P, ⌊s⌋₊ < latticeRadius (j.val - i.val))
    (hz : ∀ i : ↥D, latticeRadius (i.val - m.val) ≤ n → i ∈ S) :
    LocalReport ν D (arrayFieldLaw v a) P m n ℓ d p := by
  refine LocalReport.of_spatial (A := spatialMask L v S) (U := spatialInputs L v a S)
    spatialMask_measurable hp hs ht hv.orthogonal ha (fun _ hi => spatialMask_inside hi)
    ?_ ?_ (hvis.interactions (mul_le_mul_of_nonneg_right hℓ (zero_le_one.trans hs)))
    hdiam (hvis.active_diameter hdiam) hm hi hsep hz
  · intro i hi
    exact spatialMask_outside fun j hj h => h (hv j i (fun he => hi (he ▸ hj)))
  · intro k hk
    exact spatialMask_outside fun i hi h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, h⟩)

end UniqueCFT.Observation.Gibbs
end
