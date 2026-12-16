module

public import UniqueCFT.Conformal.Diamond.Polarization
public import UniqueCFT.Conformal.Diamond.RealTime
import Mathlib.Tactic.Module

/-! Operator and vector readings of the same diamond identities. The
translation law is real linear in the readings, so it propagates from
common-domain formulas to any fixed skew-generator evaluation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation
open scoped Topology

variable {E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- The four families of generators used in the real-time argument. -/
structure Reading (E : Type*) [AddCommGroup E] [Module ℝ E] where
  K : Point 2 → Point 2 → E
  D : E
  P : Point 2 →ₗ[ℝ] E
  B : Fin 2 → E

namespace Reading

/-- The generator at the origin recovered from radius S. -/
def origin (r : Reading E) (S : ℝ) : E := generator r.K r.P S 0

/-- Real-linear evaluation of all readings. -/
def map (r : Reading E) (φ : E →ₗ[ℝ] E') : Reading E' :=
  ⟨fun x a => φ (r.K x a), φ r.D, φ.comp r.P, φ ∘ r.B⟩

/-- Translation law, with the first-order spacetime term combined into
the physical vector field. R and S need only exceed the same cutoff. -/
def Pullback (r : Reading E) (L : ℝ) : Prop :=
  ∀ (x : Point 2) (R S : ℝ), 0 < R → L < 2*R → 0 < S → L < 2*S →
    generator r.K r.P R (-x) = r.origin S + x 0 • r.D + r.P (realTimeVector x) +
      x 1 • r.B 0 + x 2 • r.B 1

variable {r : Reading E} {L : ℝ}

theorem pullback_of_axis {ι : Type*} {U : Set (Point 2)} {F : ι → E →ₗ[ℝ] ℝ}
    (h : AxisData U L r.K r.D r.P r.B F) : r.Pullback L := by
  intro x R S hr hR hs hS
  rw [h.pullback x hr hR hs hS, origin, realTimeVector, map_sub, map_smul, map_smul]
  module

theorem Pullback.map (h : r.Pullback L) (φ : E →ₗ[ℝ] E') : (r.map φ).Pullback L := by
  intro x R S hr hR hs hS
  have he := congrArg φ (h x R S hr hR hs hS)
  simp only [origin, generator, centered, map_sub, map_add, map_smul] at he
  exact he

/-- Action of the centered generator on a translated vector. The only
small-radius term is the original special generator at the origin. -/
theorem Pullback.centered (h : r.Pullback L) (x : Point 2) {R S : ℝ}
    (hr : 0 < R) (hR : L < 2*R) (hs : 0 < S) (hS : L < 2*S) :
    centered r.K R (-x) = (R/2) • r.P time - R⁻¹ •
      (r.origin S + x 0 • r.D + r.P (realTimeVector x) + x 1 • r.B 0 + x 2 • r.B 1) := by
  rw [← h x R S hr hR hs hS, generator, smul_sub, inv_smul_smul₀ hr.ne', smul_smul,
    show R⁻¹ * (R^2 / 2) = R/2 by field_simp]
  module

end Reading

section Domain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {r : Reading (symmetricPart D)} {L : ℝ} {U : Set (Point 2)}

/-- The only scalar hypotheses on common-domain operators needed for
the vector formula are the cap and height readings and the wedge limit. -/
theorem pullback_of_expectations (hd : Dense (D : Set H)) (hu : U ∈ 𝓝 time)
    (hc : AxisCaps U L r.K expectation)
    (hh : ∀ x i, HeightReading U r.K r.D r.P x (expectation i))
    (hw : WeakWedgeLimit r.K r.B expectation) (ξ : D) :
    (r.map (skewValue ξ)).Pullback L :=
  (Reading.pullback_of_axis (r := r) (hc.data hu (separates_expectation hd) hh hw)).map _

end Domain
end UniqueCFT.Diamond
end
