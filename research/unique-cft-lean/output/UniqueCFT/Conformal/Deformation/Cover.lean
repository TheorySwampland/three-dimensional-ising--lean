module

public import UniqueCFT.Conformal.ObservationBoundRangeBox
public import UniqueCFT.Lattice.Collision.Modulus
import Mathlib.Tactic.Linarith

/-! Covering a bounded physical region by finite grids. Extending the
readout array by zero preserves a specified unobserved region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Lattice.Collision Overlap

variable {R A : ℝ} {V : Set (Point 2)} {S D : Finset Site}

/-- A quantitative ambient box that contains all sites of a bounded
physical region. Convexity and measurability are unnecessary. -/
theorem cover_of_radius (hR : 0 < R) (hV : V ⊆ Metric.closedBall 0 A)
    {m : ℕ} (hm : A * R ≤ m) (i : Site) (hi : latticePoint R⁻¹ i ∈ V) : i ∈ box m := by
  have hnorm : ‖latticePoint R⁻¹ i‖ ≤ A := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hV hi
  have he := physical_lattice_distance hR 0 i
  have hz : latticePoint R⁻¹ (0 : Site) = 0 := by ext; simp [latticePoint]
  rw [hz, sub_zero, sub_zero] at he
  rw [he, div_le_iff₀ hR] at hnorm
  exact mem_box_iff_latticeRadius_le.mpr (Nat.cast_le.mp (hnorm.trans hm))

theorem eventually_cover (hR : 0 < R) (hV : V ⊆ Metric.closedBall 0 A) :
    ∀ᶠ m : ℕ in atTop, ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ box m := by
  filter_upwards [eventually_ge_atTop ⌈A * R⌉₊] with m hm
  exact cover_of_radius hR hV ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm))

/-- Sites sampled by even cells that intersect the physical region are
also eventually in the ambient box. -/
theorem eventually_cover_even (hR : 0 < R) (hV : V ⊆ Metric.closedBall 0 A) :
    ∀ᶠ m : ℕ in atTop, ∀ x ∈ V, evenSite R x ∈ box m := by
  filter_upwards [eventually_cover hR (Set.Subset.refl (Metric.closedBall (0 : Point 2)
    (R⁻¹ + A)))] with m hm
  intro x hx
  apply hm
  rw [Metric.mem_closedBall, dist_zero_right]
  have hn : ‖x‖ ≤ A := by simpa using hV hx
  exact (norm_le_norm_sub_add _ x).trans (add_le_add (evenSite_close hR x) hn)

variable {E : Type*} [NormedAddCommGroup E] {v : ↥S → E}

theorem boxArray_silent (D : Finset Site)
    (hs : ∀ i : ↥S, latticePoint R⁻¹ i.val ∈ V → v i = 0) :
    ∀ i : ↥D, latticePoint R⁻¹ i.val ∈ V → Spin.boxArray D v i = 0 := by
  intro i hi
  by_cases h : i.val ∈ S
  · exact (extendDirection_apply v ⟨i.val, h⟩).trans (hs ⟨i.val, h⟩ hi)
  · simp [Spin.boxArray, extendDirection, h]

variable [InnerProductSpace ℝ E]

theorem boxArray_localLaw (b : E)
    (hD : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D)
    (hs : ∀ i : ↥S, latticePoint R⁻¹ i.val ∈ V → v i = 0) :
    LocalLaw D R V (exteriorPrior (Spin.boxArray D v) b) :=
  LocalLaw.exterior b hD (boxArray_silent D hs)

theorem eventually_boxArray_localLaw (hR : 0 < R) (hV : V ⊆ Metric.closedBall 0 A)
    (hs : ∀ i : ↥S, latticePoint R⁻¹ i.val ∈ V → v i = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ b : E, LocalLaw (box m) R V
      (exteriorPrior (Spin.boxArray (box m) v) b) := by
  filter_upwards [eventually_cover hR hV] with m hm
  exact fun b => boxArray_localLaw b hm hs

end UniqueCFT.Observation.Deformation
end
