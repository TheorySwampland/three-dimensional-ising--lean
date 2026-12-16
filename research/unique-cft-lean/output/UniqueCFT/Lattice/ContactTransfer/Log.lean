module

public import UniqueCFT.Entropy.Contact.Log
public import UniqueCFT.Lattice.ContactTransfer.Net
import Mathlib.Tactic.Ring

/-! The single-sequence form of the contact comparison. The logarithmic
lower envelope can vary with the shift. Its finiteness is needed only at
the radius where a real-valued arm law is requested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep PulseWord.Algebra
open QFTModel.Ising3D Filter MeasureTheory Set TopologicalSpace Real
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {t : ℕ → ℝ} {r u v : ℝ} {g : ℝ≥0∞}

theorem NetTrials.contact_le_log (ht : NetTrials Ω M r (fun j => exp (t j)) (fun _ => r))
    (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (htop : Tendsto t atTop atTop) (hr : 0 < r) (hu : 0 < u) (hv : 0 < v) :
    cutContact Ω M r 0 u v ≤ ENNReal.ofReal (min u v / r) *
      liminf (fun j => ENNReal.ofReal (straightLog (planeEntropy ν) (t j + log r))) atTop :=
  (ht.le_contactLimit ν hΩ hr hu hv tendsto_const_nhds (tendsto_exp_atTop.comp htop)).trans
    ((planeStripEntropy ν).contactLimit_le_log t hr hu.le hv.le)

theorem NetTrials.bound_of_log (ht : NetTrials Ω M r (fun j => exp (t j)) (fun _ => r))
    (ν : CriticalState) (hΩ : ‖Ω‖ = 1)
    (htop : Tendsto t atTop atTop) (hr : 0 < r) (hg : g ≠ ⊤)
    (hupp : liminf (fun j => ENNReal.ofReal (straightLog (planeEntropy ν) (t j + log r))) atTop ≤ g) :
    ContactBound Ω M r (g.toReal / r) := by
  intro u v hu hv
  apply (ht.contact_le_log ν hΩ htop hr hu hv).trans
  apply (mul_le_mul_right hupp _).trans_eq
  rw [show min u v * (g.toReal / r) = (min u v / r) * g.toReal by ring,
    ENNReal.ofReal_mul (div_nonneg (le_min hu.le hv.le) hr.le), ENNReal.ofReal_toReal hg]

/-- At each finite logarithmic lower envelope the conditional contact
has an ordinary real concave half-arm limit with the stated slope cap. -/
theorem NetTrials.armLaw_of_log [SeparableSpace H]
    (ht : NetTrials Ω M r (fun j => exp (t j)) (fun _ => r))
    (ν : CriticalState) (hΩ : ‖Ω‖ = 1) (hn : StraightNet Ω M r)
    (htop : Tendsto t atTop atTop) (hr : 0 < r) (hg : g ≠ ⊤)
    (hupp : liminf (fun j => ENNReal.ofReal (straightLog (planeEntropy ν) (t j + log r))) atTop ≤ g) :
    ArmLaw (netContact Ω M r) (g.toReal / r) :=
  hn.armLaw hΩ (div_nonneg ENNReal.toReal_nonneg hr.le)
    (ht.bound_of_log ν hΩ htop hr hg hupp)

end UniqueCFT.ContactTransfer
end
