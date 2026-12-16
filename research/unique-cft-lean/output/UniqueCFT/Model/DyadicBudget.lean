module

public import UniqueCFT.Model.Cut
public import UniqueCFT.Model.CapPrice
public import UniqueCFT.Conformal.Pressure.Budget.Radii
public import UniqueCFT.Conformal.Pressure.Budget.Construct
public import UniqueCFT.Lattice.Planar.Horizontal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A single proportion of every dyadic width gives the isolated
openings used for a rail schedule. The two directions of summation
use exactly the same prices, including the common strip constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Set Real Entropy Entropy.Isolated Entropy.Pulse Entropy.Planar
open Entropy.Pressure.Budget GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x r : ℝ} {R : WightmanFamily 2}

theorem BalancedTangent.short_budget_of_comparison
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2) (hr : 0 < r)
    (d : RailSchedule (completedGround h.field hR).net (GNS.vacuum R) r)
    (hc : Pressure.Budget.Comparison (completedGround h.field hR) (2*r)) :
    ∃ φ, Pulse.Short.Budget d (GNS.vacuum_information R) φ := by
  let D := canonical (ν := ν) h.field
  have hh := D.horizontal_removal (ν := ν) h.field (Wick.orientedPlane h.field hR)
    (GNS.represented_disk h.field hR D)
  obtain ⟨C,hC,hi⟩ := h.exists_isolated hR hα ha
  obtain ⟨κ,hκ,hd,he⟩ := choose_ratio (mul_pos two_pos hr)
    (hi.and (h.radii hα ha)) (h.capPrice_dyadic hα ha C)
  have hw := W_pos one_pos
  have hk : 0 < κ := lt_trans (by positivity : 0 < W 1/32) hκ.1
  let A := Pressure.Budget.weight * ((W 1/4)/κ)
  let φ (ρ : ℝ) := A * capPrice ν t C (log (κ*ρ))
  have hn (ρ : ℝ) : 0 ≤ φ ρ :=
    mul_nonneg (mul_nonneg weight_pos.le (by positivity)) (capPrice_nonneg hC _)
  refine ⟨φ,of_rate (h.cuts hR hα ha) d (GNS.vacuum_information R)
    (GNS.translation_vacuum R _) hn ?_ ?_ ?_⟩
  · exact (hd.1.mul_left A).congr fun n => by
      unfold φ
      rw [mul_div_assoc',show 2^n * (κ*(2*r)) = κ*(2^n*(2*r)) by ring]
  · exact (hd.2.mul_left A).congr fun n => by
      unfold φ
      rw [mul_div_assoc',show κ*(2*r)/2^n = κ*((2*r)/2^n) by ring]
  rintro ρ s hρ _ ⟨n,j,hwidth⟩
  have hb := he n j
  rw [← hwidth] at hb
  have hkρ := mul_pos hk hρ
  have eq := seriesCost_eq_capPrice (C := C) hkρ hb.2.2.1 (W ρ/4)
  have hal : Cheap (completedGround h.field hR) ρ (κ*ρ) (radiusFee ν t C) := by
    refine ⟨hρ,ratio_mem hκ hρ,hb.1,?_⟩
    rw [eq]
    exact mul_nonneg (div_nonneg (div_nonneg (W_pos hρ).le (by norm_num)) hkρ.le)
      (capPrice_nonneg hC _)
  have heq : φ ρ = Pressure.Budget.weight * seriesCost (κ*ρ) (W ρ/4) (radiusFee ν t C) := by
    unfold φ A
    rw [eq,W_mul ρ, show W 1 * ρ / 4 / (κ*ρ) = W 1/4/κ by field_simp, mul_assoc]
  rw [heq]
  intro L b
  exact hc.rate (h.cuts hR hα ha) (GNS.vacuum_information R) (GNS.completed_local h.field hR)
    hh d.tests hal b

end UniqueCFT
end
