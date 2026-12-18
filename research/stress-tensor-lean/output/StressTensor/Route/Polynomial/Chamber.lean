module

public import StressTensor.Route.Polynomial.Average
import UniqueCFT.Lattice.Even.Cell
import UniqueCFT.Lattice.Even.WickLimit

/-! The complete orbit sum can be recentered at any of its four labels.
Consequently no support or mesh-margin restriction is needed to read a
bounded physical window from finitely many squared channel amplitudes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Sampling
open StressTensor.Orbit StressTensor.Separation

theorem orbitSite_comp (g h : Fin 4) (x : Site) :
    orbitSite g (orbitSite h x) = orbitSite (op g h) x := by
  have he : latticePoint 1 (orbitSite g (orbitSite h x)) =
      latticePoint 1 (orbitSite (op g h) x) := by
    simp only [orbitSite_apply, act_op]
  funext i
  simpa only [latticePoint, one_mul, Int.cast_inj] using congrFun he i

theorem orbitReading_recenter (a h : Fin 4) (x : Site) (σ : SpinConfiguration) :
    orbitReading a (orbitSite h x) σ = orbitReading a x σ := by
  have he (g : Fin 4) : op (op g a) h = op (op g h) a := by
    rw [op_assoc, op_comm a h, op_assoc]
  simpa only [orbitReading, orbitSite_comp, he, shift_apply] using
    Equiv.sum_comp (shift h) (fun g => spinValue σ (orbitSite g x) * spinValue σ (orbitSite (op g a) x))

theorem orbit_chamber (x : Site) : ∃ g : Fin 4, coordinate.accept (orbitSite g x) := by
  rcases le_total 0 (x 0) with hx | hx <;> rcases le_total 0 (x 1) with hy | hy
  · exact ⟨0, by simpa [coordinate, coordinateChamber, orbitSite] using And.intro hx hy⟩
  · exact ⟨2, by simpa [coordinate, coordinateChamber, orbitSite] using And.intro hx hy⟩
  · exact ⟨1, by simpa [coordinate, coordinateChamber, orbitSite] using And.intro hx hy⟩
  · exact ⟨3, by simpa [coordinate, coordinateChamber, orbitSite] using And.intro hx hy⟩

theorem orbitReading_all (a : Fin 4) (x : Site) : ReadsSquares coordinate (orbitReading a x) := by
  obtain ⟨g, hg⟩ := orbit_chamber x
  rw [← show orbitReading a (orbitSite g x) = orbitReading a x from
    funext (orbitReading_recenter a g x)]
  exact orbitReading_squares a hg

theorem orbitAverage_all {k : ℕ} {a : ℝ} (ν : CriticalState) (p : NormalizationTest)
    (P : Grid a) (R : ℝ) (d : Fin k → Fin 4) (W : Config 2 k → ℝ) (ha : 0 < a) :
    ReadsSquares coordinate (orbitAverage ν p P R d W) := by
  obtain ⟨S, hs⟩ := P.exists_cover ha R
  choose g hg using orbit_chamber
  let z (v : Site) := orbitSite (g v) v
  refine ⟨S.image z, fun σ τ h => integral_congr_ae ?_⟩
  filter_upwards [ae_configuration R k] with x hx
  apply congrArg (W x * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  let u := P.site (x i)
  have hz := h (z u) (Finset.mem_image_of_mem z (hs _ (hx.2 i))) (hg u)
  rw [← orbitReading_recenter (d i) (g u) u σ, ← orbitReading_recenter (d i) (g u) u τ,
    orbitReading_eq, orbitReading_eq]
  simp only [← show z u = orbitSite (g u) u from rfl, hz]

end StressTensor.Route
end
