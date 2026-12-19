module

public import StressTensor.IsingIII.Conservation.LocalConservation
import StressTensor.IsingIII.Conservation.Critical.Main
import StressTensor.IsingIII.Conservation.Contact.Main

/-! # Exact responses in the original spin state -/

@[expose] public section
noncomputable section

namespace QFTModel.Ising3D.StatisticalMechanics.LocalConservation

open MeasureTheory

variable {β : ℝ} {m : ℕ} {J : Fin 3 → Reading}
  {S V : Finset Site} {G : Reading} {v : Site → ℝ}

/-- Exact finite-support Ward cancellation in any free-boundary state. -/
theorem free_relative_translation {ν : ProbabilityMeasure SpinConfiguration}
    (hν : IsFreeBoundaryState β ν) (hβ : 0 < β)
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact β m (divergence J))
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.toMeasure) = 0 :=
  StressTensor.IsingIII.Conservation.Lattice.free_of_relative
    (m := m) (J := J) (S := S) (V := V) (G := G) (v := v)
    StressTensor.IsingIII.Conservation.Lattice.relative hν hβ hJ hc hG hv hf

/-- At the critical temperature no positivity hypothesis needs to be
supplied separately. -/
theorem critical_relative_translation (ν : CriticalState)
    (hJ : ∀ i, Reads (box m) (J i)) (hc : Contact criticalBeta m (divergence J))
    (hG : Reads S G) (hv : ∀ p, p ∉ V → v p = 0) (hf : Flat (margin m) S v) :
    (∫ σ, response J G V v σ ∂ν.val.toMeasure) = 0 :=
  StressTensor.IsingIII.Conservation.Lattice.critical_of_relative
    (m := m) (J := J) (S := S) (V := V) (G := G) (v := v)
    StressTensor.IsingIII.Conservation.Lattice.relative ν hJ hc hG hv hf

end QFTModel.Ising3D.StatisticalMechanics.LocalConservation
