module

public import UniqueCFT.Model.Report.Null.ReadGauge
public import UniqueCFT.Lattice.Report.Null.Lawful
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The energy coordinates are continuous for the rapid topology.
Consequently the actual invisible subspace is closed, as the
intersection of the kernels over all energies. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial (level finite_level)
open _root_.UniqueCFT.Report.Radial (Weight)
open scoped Classical

local instance (priority := high) readTopology (Y : Type) : TopologicalSpace ↥(localized Y) := localTopology Y

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Δ R : ℝ} (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    {Y : Type} [Fintype Y] {J : Kernel Y}

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

theorem radialRead_continuous (hL : Local J R) (hr : R < 1/2) (a : Y) (d : ℝ) :
    Continuous (radialRead hμ hcf hL hr a d) := by
  apply WithSeminorms.continuous_of_isBounded (local_withSeminorms Y)
    (norm_withSeminorms ℝ ↥(level hcf.1 d))
  refine Seminorm.IsBounded.of_real fun _ => ?_
  obtain ⟨k,C,h⟩ := radialRead_gauge hμ hcf hL hr a d
  exact ⟨{k},C,fun f => by rw [Finset.sup_singleton]; exact h f⟩

theorem radialRead_scalar (hL : Local J R) (hr : R < 1/2) (a : Y) (d : ℝ)
    (l : ↥(level hcf.1 d) →ₗ[ℝ] ℝ) :
    Continuous (fun f => l (radialRead hμ hcf hL hr a d f)) := by
  have := finite_level hμ hcf.1 d
  exact l.continuous_of_finiteDimensional.comp (radialRead_continuous hμ hcf hL hr a d)

variable {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n} {K : Kernel P.menu.A}
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]

include hμ hcf in
theorem rapidNull_closed_of_law (h : Fixed P i μ n hn Δ K)
    (hL : Local K R) (hr : R < 1/2)
    {Q : Site → (Site → P.menu.A) → Law P.menu.A} {a : P.menu.A}
    (hl : Lawful (table μ hL) Q a) :
    IsClosed (rapidNull Q a : Set ↥(localized P.menu.A)) := by
  have he : (rapidNull Q a : Set ↥(localized P.menu.A)) =
      ⋂ d : ℝ, {f | radialRead hμ hcf hL hr a d f = 0} := by
    ext f
    rw [Set.mem_iInter]
    exact coordinates_iff hμ hcf h hL hr hl f
  rw [he]
  exact isClosed_iInter fun d =>
    isClosed_eq (radialRead_continuous hμ hcf hL hr a d) continuous_const

include hμ hcf in
theorem rapidNull_closed (h : Fixed P i μ n hn Δ K) (hL : Local K R) (hr : R < 1/2)
    (w : Weight) (a : P.menu.A) :
    IsClosed (rapidNull (kernel w (encoded P μ K w a)) a : Set ↥(localized P.menu.A)) :=
  rapidNull_closed_of_law hμ hcf h hL hr (h.realized.lawful hL w a)

end UniqueCFT.Report.Null
end
