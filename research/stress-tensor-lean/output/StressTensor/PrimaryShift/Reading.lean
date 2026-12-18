module

public import StressTensor.PrimaryShift.Exterior
public import StressTensor.Center
import NonzeroQFT.AtlasUpperCubeGeometry

/-! At positive mesh the centered pair reading is exactly a covariance
with the common outer-shell product. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Report.Response
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius spinCorrelation axialCorrelation)
open StressTensor.Joint
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {z : ℝ → NormalizationFactor}
    {a ρ : ℝ} {k m : ℕ} {p : Fin k → Site} {q : Fin m → Site} {u v : Site}

theorem two_more (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (u v : Site) :
    latticeMoment ν z ℓ a p (Fin.cons u (Fin.cons v q)) A =
      (z a : ℝ)^2 * ∫ σ, pairSpin u v σ * (∏ i, raw z ℓ a p q A i σ) ∂ν.val.toMeasure := by
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only [pairSpin]
  simp only [Fintype.prod_sum_type, raw, Sum.elim_inl, Sum.elim_inr, stress, magnetic,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

theorem Spaced.cov (h : Spaced p q (layer ρ a)) (ν : CriticalState)
    (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (A : Fin k → Tensor)
    (hu : latticeRadius u ≤ layer ρ a) (hv : latticeRadius v ≤ layer ρ a) :
    latticeMoment ν z ℓ a p (Fin.cons u (Fin.cons v q)) A -
      ((z a : ℝ)^2 * spinCorrelation ν (v-u)) * latticeMoment ν z ℓ a p q A =
      (z a : ℝ)^2 * spinCov ν (pairSpin u v) (exterior ν z ℓ ρ a p q A) := by
  have he : ∀ w ∈ ({u} ∪ {v} : Finset Site), latticeRadius w ≤ layer ρ a := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · rw [Finset.mem_singleton.mp hw]; exact hu
    rw [Finset.mem_singleton.mp hw]; exact hv
  rw [two_more, h.insert ν z ℓ A (pairSpin_local _ _) he, h.expectation ν z ℓ A,
    ← spin_pair ν u v, mul_assoc, ← mul_sub]
  rfl

/-- One common constant works for all outer words and their actual positions.
Only the first absolute moment of the shell product remains. -/
theorem lattice_centered_bound (ν : CriticalState) :
    ∃ (n b : ℕ) (C : ℝ), 0 < n ∧ 3 ≤ b ∧ 0 < C ∧
      ∀ (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a ρ : ℝ) (s : ℕ),
      n ≤ s → b*s ≤ ⌊ρ/a⌋₊ → ∀ u v : Site,
      latticeRadius u ≤ 3*s → latticeRadius v ≤ 3*s → 2*s ≤ latticeRadius (u-v) →
      ∀ {k m : ℕ} (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor),
      Spaced p q (layer ρ a) →
      |latticeMoment ν z ℓ a p (Fin.cons u (Fin.cons v q)) A -
        ((z a : ℝ)^2 * spinCorrelation ν (v-u)) * latticeMoment ν z ℓ a p q A| ≤
      C * ((z a : ℝ)^2 * axialCorrelation ν ⌊ρ/a⌋₊) * size ν (exterior ν z ℓ ρ a p q A) := by
  obtain ⟨n,b,C,hn,_,hc,h⟩ := pair_covariance ν 3
  refine ⟨n,max 3 b,C,hn,le_max_left _ _,hc,?_⟩
  intro z ℓ a ρ s hs hr u v hu hv hsep k m p q A hp
  have h₁ := (Nat.mul_le_mul_right s (le_max_left 3 b)).trans hr
  have h₂ := (Nat.mul_le_mul_right s (le_max_right 3 b)).trans hr
  have hl : ⌊ρ/a⌋₊ ≤ layer ρ a := Nat.le_succ _
  have hb := h s _ hs h₂ u v hu hv hsep _ _ (exterior_local ν z ℓ ρ a p q A)
    (fun w hw => hl.trans (hp.outside w hw))
  rw [hp.cov ν z ℓ A (hu.trans (h₁.trans hl)) (hv.trans (h₁.trans hl)), abs_mul,
    abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq (by ring)

end StressTensor.PrimaryShift
end
