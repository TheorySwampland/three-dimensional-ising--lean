module

public import UniqueCFT.Lattice.Contact.HitPatch
public import UniqueCFT.Lattice.Observation.SpatialRange

/-! Local reports for a surface patch when the two arrays are realized
by spatial profiles rather than a finite coordinate partition. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gibbs

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Mixing Overlap MeasureTheory

variable {ν : CriticalState} {D I : Finset Site} {o : Site} {m : ↥D}
    {s b d r t : ℕ} {τ p t' : ℝ}
    {X : Type} [MeasurableSpace X] {μ : Measure X}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {L : E →ₗᵢ[ℝ] Lp ℝ 2 μ}

/-- Bounds depend only on the spatial separation of the supports and
on the stated dose bounds. Null-set intersections are permitted. -/
theorem LocalReport.of_spatialRange_patch {v : ↥D → E} {a : ↥I → E}
    (hp : 1 < p) (hb : 1 ≤ b) (hs : 0 < s)
    (hd : b * s < d) (ht : r + 2 * d ≤ t) (hm : m ∈ surface D o t)
    (ht' : 1 ≤ t') (hv : SpatialCells L v) (ha : SpatialCells L a)
    (hrange : SpatialRange L v a (2 * ((b * s : ℕ) : ℝ)) (2 * t'))
    (hupper : ∀ i, 2 * p * ‖v i‖ ^ 2 ≤ τ / varianceScale ν ((b * s : ℕ) : ℝ))
    (hupper' : ∀ i, ‖a i‖ ^ 2 ≤ τ / varianceScale ν t') :
    LocalReport ν D (arrayFieldLaw v a) (surface D o r) m (b * s) 2 τ p :=
  of_spatialRange (S := inside D m.val (b * s)) (by linarith)
    (by exact_mod_cast Nat.mul_pos hb hs) ht' le_rfl hv ha hrange
    (inside_diameter D m.val (b * s)) hupper hupper' (inside_separated hd ht hm)
    (fun _ hi => mem_inside.mpr hi)

end UniqueCFT.Observation.Gibbs
end
