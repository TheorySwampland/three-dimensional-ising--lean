module

public import UniqueCFT.Lattice.Transfer.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing all seams at a fixed physical cost
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Germ

open MeasureTheory Filter Bornology Entropy Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {l D ε : ℝ} {U : Set ℂ} {a : ℕ → ℝ}

theorem exists_uniform_retreat (ν : CriticalState) (ha : IsVanishingMesh a)
    (hU : IsBounded U) (hl : 0 < l) (hD : 0 < D) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < l / 10 ∧
      ∀ᶠ n in atTop, ∀ {S T : Finset Site} {F G : SpinConfiguration → ℝ},
        (∀ x ∈ S, x 0 = 0) → (∀ x ∈ S, planePoint (a n) x ∈ U) →
        (∀ y ∈ T, ∀ z ∈ U, D ≤ dist (latticePoint (a n) y) (lift z)) →
        SpinLocal S F → (∀ τ, |F τ| ≤ 1) → SpinLocal T G → (∀ τ, |G τ| ≤ 1) →
        |(∫ τ, G τ * F τ ∂ν.val.toMeasure) -
          ∫ τ, G τ * recordPrediction ν.val S (retained hU hl η (a n) S) F τ
            ∂ν.val.toMeasure| ≤ ε := by
  obtain ⟨p⟩ := exists_power ν
  obtain ⟨C, hC, hc⟩ := exists_record_cost p ν hU hl hD
  have hb : 0 < p.α - 1 / 2 := sub_pos.mpr p.hα
  have ht := ha.2.add ha.2
  rw [add_zero] at ht
  have hs := (ht.rpow_const (p := p.α - 1 / 2) (Or.inr hb.le)).const_mul C
  rw [Real.zero_rpow hb.ne', mul_zero] at hs
  have hd := ht.const_mul (3 * (p.b : ℝ))
  rw [mul_zero] at hd
  obtain ⟨k, hk, hd', hs'⟩ :=
    ((ha.2.eventually_lt_const (show 0 < l / 10 by positivity)).and
      ((hd.eventually_le_const hD).and (hs.eventually_le_const he))).exists
  refine ⟨a k, ha.1 k, hk, ?_⟩
  filter_upwards [ha.2.eventually_le_const (ha.1 k)] with n hn
  intro S T F G hp hu ht lf hf lg hg
  have hle : a k + a n ≤ a k + a k := add_le_add_right hn _
  have h₀ := ha.1 k
  have h₁ := ha.1 n
  have hw := (mul_le_mul_of_nonneg_left hle
    (by positivity : 0 ≤ 3 * (p.b : ℝ))).trans hd'
  have hh := hc h₁ h₀ (by linarith) hw hp hu ht lg hg
  have hcost : C * (a k + a n) ^ (p.α - 1 / 2) ≤ ε :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hb.le) hC.le).trans hs'
  exact (pairing_error ν.val (by positivity) (retained_subset hU hl _ _ _) lg lf hf hh).trans hcost

end UniqueCFT.Narrow.Germ
end
