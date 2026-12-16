module

public import UniqueCFT.Lattice.Report.BlockMean
public import UniqueCFT.Lattice.Report.Critical
import Mathlib.Tactic.Linarith

/-! Relative comparison, uniform in every exterior record and every
nonnegative central statistic. No bound on the reciprocal of the
conditioning probability is used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open IsingI.BoxHit (density)
open scoped Classical

variable {ν : CriticalState} {ε : ℝ}

/-- Compact nonnegative central readings are almost unchanged by an
arbitrary nonnegative distant likelihood. -/
def Shield (ν : CriticalState) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ S T : Finset Site,
    (∀ x ∈ S, latticeRadius x ≤ r) → (∀ x ∈ T, d*r ≤ latticeRadius x) →
    ∀ F G : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T G →
    (∀ σ, 0 ≤ F σ) → (∀ σ, 0 ≤ G σ) → 0 < ∫ σ, G σ ∂ν.val.toMeasure →
    (∫ σ, G σ * F σ ∂ν.val.toMeasure) / (∫ σ, G σ ∂ν.val.toMeasure) ∈
      Set.Icc ((1-ε) * ∫ σ, F σ ∂ν.val.toMeasure) ((1+ε) * ∫ σ, F σ ∂ν.val.toMeasure)

theorem exists_shield (ν : CriticalState) (he : 0 < ε) : ∃ d : ℕ, 2 ≤ d ∧ Shield ν d ε := by
  obtain ⟨a, C, ha, hc, h⟩ := exists_exterior_crossRatio ν
  obtain ⟨b, _, hcost⟩ := exists_density_cost_le_half ν (C / ε)
  let d := max a b
  refine ⟨d, ha.trans (le_max_left _ _), ?_⟩
  intro r hr S T hs ht F G hf hg hp hq hden
  have h₀ := critical_covariance h hc.le hr (Nat.mul_le_mul_right r (le_max_left a b))
    (o := 0) (S := S) (T := T) (by simpa only [sub_zero] using hs)
    (by simpa only [sub_zero] using ht) hf hg
  have h₁ := hcost r (d*r) hr (Nat.mul_le_mul_right _ (le_max_right _ _))
  rw [div_mul_eq_mul_div, div_le_iff₀ he] at h₁
  have h₂ : C * Real.sqrt (density ν (d*r) / density ν r) ≤ ε := by linarith only [h₁, he]
  have hx : (∫ σ, |F σ| ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure :=
    integral_congr_ae (ae_of_all _ fun σ => abs_of_nonneg (hp σ))
  have hy : (∫ σ, |G σ| ∂ν.val.toMeasure) = ∫ σ, G σ ∂ν.val.toMeasure :=
    integral_congr_ae (ae_of_all _ fun σ => abs_of_nonneg (hq σ))
  rw [hx, hy] at h₀
  have h₃ := abs_le.mp (h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₂ (integral_nonneg hp)) hden.le))
  simp_rw [mul_comm (G _) (F _)]
  exact ⟨(le_div_iff₀ hden).mpr (by linarith only [h₃.1]),
    (div_le_iff₀ hden).mpr (by linarith only [h₃.2])⟩

variable {I A B : Type} [Fintype A] [Fintype B] {d r : ℕ}

theorem Shield.conditioned (h : Shield ν d ε) (hr : 0 < r)
    (K : I → Instrument A) (J : Instrument B) (f : B → ℝ) (hf : ∀ y, 0 ≤ f y)
    (s : Finset I) (a : I → A)
    (hs : ∀ x ∈ J.sites, latticeRadius x ≤ r)
    (ht : ∀ i ∈ s, ∀ x ∈ (K i).sites, d*r ≤ latticeRadius x) :
    (Instrument.conditioned K ν.val s a J).mean f ∈
      Set.Icc ((1-ε) * (J.law ν.val).mean f) ((1+ε) * (J.law ν.val).mean f) := by
  rw [Instrument.conditioned_mean, Instrument.law_mean]
  refine h r hr _ _ hs ?_ _ _ (J.mean_local f) (Instrument.likelihood_local K s a)
    (fun σ => (J.kernel σ).mean_nonneg hf)
    (fun σ => (Instrument.likelihood_positive K s a σ).le)
    (Instrument.likelihood_integral_pos K ν.val s a)
  intro x hx
  obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
  exact ht i hi x hx

end UniqueCFT.Report
end
