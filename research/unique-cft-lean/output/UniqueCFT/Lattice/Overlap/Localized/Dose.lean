module

public import UniqueCFT.Lattice.Overlap.Calibration

/-! A dose is tested only at sites that can enter a local truncation.
The far boundary fields may be arbitrarily strong. The true input bound
is needed only at sites which pair with one of these nearby sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open MeasureTheory QFTInfra.Foundation Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped RealInnerProductSpace Classical

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D I : Finset Site} {v : ↥D → B} {a : ↥I → B}
    {ν : CriticalState} {C u l R T : ℝ} {x : ↥D}

/-- The weights queried by the model box of radius lR at x and the
true inputs pairing with that box. -/
def SiteDose (ν : CriticalState) (C l R T : ℝ) (v : ↥D → B) (a : ↥I → B) (x : ↥D) : Prop :=
  ∀ i : ↥D, (latticeRadius (i.val - x.val) : ℝ) ≤ l * R →
    ‖v i‖ ^ 2 ≤ C / varianceScale ν R ∧
    ∀ k : ↥I, ⟪v i, a k⟫ ≠ 0 → ‖a k‖ ^ 2 ≤ C / varianceScale ν T

theorem SiteDose.of_global (hv : ∀ i, ‖v i‖ ^ 2 ≤ C / varianceScale ν R)
    (ha : ∀ k, ‖a k‖ ^ 2 ≤ C / varianceScale ν T) (l : ℝ) (x : ↥D) :
    SiteDose ν C l R T v a x :=
  fun i _ => ⟨hv i,fun k _ => ha k⟩

theorem SiteDose.mono (h : SiteDose ν C l R T v a x) (hR : 0 < R) (hu : u ≤ l) :
    SiteDose ν C u R T v a x :=
  fun i hi => h i (hi.trans (mul_le_mul_of_nonneg_right hu hR.le))

theorem localInclusion_radius {s : ℝ} (hs : 1 ≤ s) (x : ↥D) (i : ↥(localBox x s)) :
    (latticeRadius ((localInclusion x s i).val - x.val) : ℝ) ≤ s :=
  (Nat.cast_le.mpr (Finset.mem_filter.mp i.property).2).trans
    (Nat.floor_le (zero_le_one.trans hs))

theorem SiteDose.model (h : SiteDose ν C u R T v a x) (hs : 1 ≤ u * R)
    (i : ↥(localBox x (u * R))) :
    ‖v (localInclusion x (u * R) i)‖ ^ 2 ≤ C / varianceScale ν R :=
  (h _ (localInclusion_radius hs x i)).1

theorem SiteDose.input (h : SiteDose ν C u R T v a x) (hs : 1 ≤ u * R)
    (k : ↥(visible v a x (u * R))) :
    ‖a k.val‖ ^ 2 ≤ C / varianceScale ν T := by
  obtain ⟨i,hi⟩ := (Finset.mem_filter.mp k.property).2
  exact (h _ (localInclusion_radius hs x i)).2 k.val hi

theorem SiteDose.active {μ : Measure (Point 2)} {r : Point 2 → ↥D}
    (h : ∀ᵐ y ∂μ, SiteDose ν C u R T v a (r y)) (i : ↥(activeSites μ r)) :
    SiteDose ν C u R T v a i.val := by
  obtain ⟨y,hy,hs⟩ := activeSites_witness i h
  rwa [← hy]

end UniqueCFT.Overlap
end
