module

public import UniqueCFT.Model.RangeBudget
public import UniqueCFT.Conformal.Pressure.Budget.Fee
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-length estimates on a general lattice tangent. There are
two radius choices. At a given radius one chooses a good proportion
of the opening. For integration in the radius a fixed proportion
works outside a single null set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open MeasureTheory Set Real Geometry.Wedge Entropy Entropy.Pulse Entropy.Isolated
open Entropy.Pressure.Budget Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {mesh : ℕ → ℝ}
    {R : WightmanFamily 2} {r κ : ℝ} {F : ℝ → ℝ}
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hR : IsWightmanReconstruction μ R)
    (D : CutData (completedKinematics hμ hR).system)
    (hc : IsolatedCost (vacuum R) (planeNet (completedGround hμ hR).net))
    (ht : ThinRange (vacuum R) (planeNet (completedGround hμ hR).net))
    (hthin : ThinControl (vacuum R) (planeNet (completedGround hμ hR).net))
    (hF : ∀ x, 0 ≤ F x)
    (hs : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)), DyadicSummable F z)
    (hf : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ)),
      FixedBoundAt (vacuum R) (planeNet (completedGround hμ hR).net) (F (log z)) z)

include D hc ht hF

theorem completed_budget_at_ratio
    (hκ : κ ∈ Ioo (W 1/32) (W 1/16))
    (hd : DyadicSummable F (κ*(2*r)))
    (he : ∀ n j : ℕ, let z := κ*(2*r/2^n*2^j)
      FixedBoundAt (vacuum R) (planeNet (completedGround hμ hR).net) (F (log z)) z)
    (d : RailSchedule (completedGround hμ hR).net (vacuum R) r) :
    Pulse.Short.Budget d (vacuum_information R) (feeAt F κ) := by
  have hu : Pressure.Budget.Comparison (completedGround hμ hR) (2*r) :=
    completed_comparison_of_range hμ hR D ht (2*r)
  let D₀ := completedCutData hμ hR (completed_generic hμ hR hc)
  refine of_rate D₀ d (vacuum_information R) (translation_vacuum R _)
    (feeAt_nonneg hF _) ?_ ?_ ?_
  · exact (hd.1.mul_left (Pressure.Budget.weight*17)).congr fun n => by
      rw [mul_div_assoc',feeAt,show 2^n * (κ*(2*r)) = κ*(2^n*(2*r)) by ring,mul_assoc]
  · exact (hd.2.mul_left (Pressure.Budget.weight*17)).congr fun n => by
      rw [mul_div_assoc',feeAt,show κ*(2*r)/2^n = κ*((2*r)/2^n) by ring,mul_assoc]
  rintro ρ s hρ _ ⟨n,j,hwidth⟩
  have hb : FixedBoundAt (vacuum R) (planeNet (completedGround hμ hR).net)
      (F (log (κ*ρ))) (κ*ρ) := by rw [hwidth]; exact he n j
  have hp : FixedCheap (completedGround hμ hR) ρ (κ*ρ) (F (log (κ*ρ))) :=
    ⟨hρ,ratio_mem hκ hρ,hb,hF _⟩
  intro L b
  exact Pressure.Budget.Comparison.fixed_rate hu D (vacuum_information R)
    (completed_local hμ hR) (completed_horizontal hμ hR) hc d.tests hp b

include hs hf

theorem completed_short_budget_of_range (hr : 0 < r)
    (d : RailSchedule (completedGround hμ hR).net (vacuum R) r) :
    ∃ φ, Pulse.Short.Budget d (vacuum_information R) φ := by
  obtain ⟨κ,hκ,hd,he⟩ := choose_ratio (mul_pos two_pos hr) hf hs
  exact ⟨feeAt F κ,completed_budget_at_ratio hμ hR D hc ht hF hκ hd he d⟩

theorem completed_short_budget_ae :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ∀ d : RailSchedule (completedGround hμ hR).net (vacuum R) r,
        Pulse.Short.Budget d (vacuum_information R) (fees F) := by
  have hκ := factor_pos
  have hh := ae_mul hs (mul_pos hκ two_pos)
  have hb : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ n j : ℕ,
      let z := factor*(2*r/2^n*2^j)
      FixedBoundAt (vacuum R) (planeNet (completedGround hμ hR).net) (F (log z)) z := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro j
    filter_upwards [ae_mul hf (by positivity : 0 < factor*(2/2^n*2^j))] with r hr
    dsimp only
    rw [show factor*(2*r/2^n*2^j) = r*(factor*(2/2^n*2^j)) by ring]
    exact hr
  filter_upwards [hh,hb] with r hd he
  rw [show r*(factor*2) = factor*(2*r) by ring] at hd
  exact fun d => completed_budget_at_ratio hμ hR D hc ht hF factor_mem hd he d

omit ht in
include hthin in
theorem completed_short_budget
    (hr : 0 < r) (d : RailSchedule (completedGround hμ hR).net (vacuum R) r) :
    ∃ φ, Pulse.Short.Budget d (vacuum_information R) φ :=
  completed_short_budget_of_range hμ hR D hc hthin.range hF hs hf hr d

end UniqueCFT.GNS
end
