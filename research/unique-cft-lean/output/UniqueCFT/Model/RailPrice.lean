module

public import UniqueCFT.Model.RailSection
public import UniqueCFT.Conformal.Pressure.Budget.Interior
public import UniqueCFT.Conformal.Modular.Table.RailWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rail tests and the interior cap price

Each width admits an actual lattice cap at a good radius. This
pointwise choice suffices to construct the signed schedule before
making the dyadic choice for a uniform estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.BalancedTangent

open MeasureTheory Set Entropy Entropy.Pulse Entropy.Isolated Entropy.Planar
open Entropy.Pressure Entropy.Pressure.Budget GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x : ℝ} {R : WightmanFamily 2}
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem cheap {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r g, Cheap (completedGround h.field hR) ρ r g := by
  obtain ⟨C,hC,hi⟩ := h.exists_isolated hR hα ha
  have hw := W_pos hρ
  obtain ⟨r,hr,hh⟩ := exists_cap_radius (by positivity : 0 < W ρ/32)
    (by linarith only [hw] : W ρ/32 < W ρ/16) hi
  have hp : 0 < r := lt_trans (by positivity) hr.1
  refine ⟨r,radiusFee ν t C,hρ,hr,?_,?_⟩
  · intro L m e
    have hb := hh 0 (L := L) (m := m) (e := e)
    rw [pow_zero,one_mul] at hb
    exact hb
  apply add_nonneg (mul_nonneg (by positivity) (radiusFee_nonneg hC hp.le))
  apply tsum_nonneg
  intro j
  exact mul_nonneg (by positivity) (radiusFee_nonneg hC (by positivity))

theorem rail_tests (a L : ℝ) : RailTests (completedGround h.field hR).net a L :=
  RailTests.of_system (h.cuts hR hα ha) (GNS.completed_local h.field hR)
    (GNS.completed_reflection h.field hR)

theorem upper_room_of_comparison {a : ℝ} (hc : Comparison (completedGround h.field hR) a) :
    UpperRoom (completedGround h.field hR) a :=
  hc.upper_room (h.cuts hR hα ha) (GNS.vacuum_information R)
    (GNS.completed_local h.field hR) (GNS.completed_horizontal h.field hR)
    (h.rail_tests hR hα ha a) (h.cheap hR hα ha)

end UniqueCFT.BalancedTangent
end
