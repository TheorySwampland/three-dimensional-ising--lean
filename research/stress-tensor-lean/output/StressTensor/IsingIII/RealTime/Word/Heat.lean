module

public import StressTensor.IsingIII.RealTime.Smear
public import StressTensor.IsingIII.RealTime.Band.Core

/-! Positive heat followed by a smeared field, on the whole Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology SchwartzMap

variable {R : WightmanFamily 2} (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) {ε : ℝ}

theorem heated_graph (hε : 0 < ε) (k : ℕ) (x : GNS.space R) :
    graphNorm k (P.field f ((timeHeat R).T ε x)) ≤
      P.constant k * Oscillation.testSize (k+5) f *
        (1 + (((k+3 : ℕ) : ℝ)+1) / ε)^(k+3) * ‖x‖ := by
  rw [mul_assoc _ (_ ^ _) ‖x‖]
  exact (P.loss f (smooth_heat (spectrum R) hε x) k).trans
    (mul_le_mul_of_nonneg_left (Band.heat_power_bound (spectrum R) hε (k+3) x)
      (mul_nonneg (P.constant_nonneg k) (Oscillation.testSize_nonneg _ f)))

/-- A positive time step pays all three powers of energy. -/
def heated (hε : 0 < ε) : GNS.space R →L[ℂ] GNS.space R :=
  LinearMap.mkContinuous
    ({ toFun := fun x => P.field f ((timeHeat R).T ε x)
       map_add' := fun x y => by
         rw [map_add]
         exact P.field_add f (smooth_heat (spectrum R) hε x) (smooth_heat (spectrum R) hε y)
       map_smul' := fun c x => by
         change P.field f (continuation (spectrum R) (vertical ε) (c • x)) = _
         rw [map_smul]
         exact P.field_smul f c (smooth_heat (spectrum R) hε x) } :
      GNS.space R →ₗ[ℂ] GNS.space R)
    (P.constant 0 * Oscillation.testSize 5 f * (1 + 4 / ε)^3)
    (fun x => by
      have h := P.heated_graph f hε 0 x
      norm_num at h
      exact h)

theorem heated_apply (hε : 0 < ε) (x : GNS.space R) :
    P.heated f hε x = P.field f ((timeHeat R).T ε x) := rfl

theorem heated_norm (hε : 0 < ε) :
    ‖P.heated f hε‖ ≤ P.constant 0 * Oscillation.testSize 5 f * (1 + 4 / ε)^3 := by
  apply ContinuousLinearMap.opNorm_le_bound
  · exact mul_nonneg (mul_nonneg (P.constant_nonneg 0) (Oscillation.testSize_nonneg 5 f))
      (by positivity)
  intro x
  have h := P.heated_graph f hε 0 x
  norm_num at h
  exact h

end StressTensor.IsingIII.RealTime.PointMatrix
end
