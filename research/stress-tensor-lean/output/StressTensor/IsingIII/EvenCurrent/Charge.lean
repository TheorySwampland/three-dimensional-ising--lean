module

public import StressTensor.IsingIII.EvenCurrent.Partition.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same state records the constant flux around any magnetic point.
After translation and dilation the scaling factor is exactly the factor
of the inserted state. Hence no radius enters the coefficients of the
global sum over a separated configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {u q : Space μ} {χ : RealTest}

/-- A centered charge record at the unit sphere represents the same
insertion after moving the enclosing ball. -/
theorem record_at {J : Odd.Field μ} (hJ : Odd.Conserved hμ hcf.1 d J)
    (hχ : Odd.Cutoff χ) (j : Fin 3) (he : e = d + Δ - 2) (hq : Mode hcf.1 e q)
    (hrec : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 →
      Records q (fun G => moment hμ hcf.1 d J s χ (insertAt hμ hcf.1 Δ u 0 s) G
        (fun _ => 1) j))
    {x : Point 2} {s R : ℝ} {G : Ambient μ} (hR : 0 < R) (hs : 0 < s)
    (hsR : s ≤ R/1024) (hG : G ∈ localSpace μ (outsideAt x R)) :
    ⟪insertAt hμ hcf.1 e q x s, G⟫ =
      moment hμ hcf.1 d J s (rescale χ x R hχ.compact hR)
        (insertAt hμ hcf.1 Δ u x s) G (fun _ => 1) j := by
  have ht := div_pos hs hR
  have hl : s/R ≤ 1/1024 := (div_le_iff₀ hR).mpr (by linarith only [hsR])
  have hr := hrec ht hl _ (unplace_outside hμ hcf.1 hR hG)
  dsimp only at hr
  rw [moment_rescale_one hμ hcf.1 hJ.mode hχ.compact hR ht ht,
    mul_div_cancel₀ s hR.ne', ← he] at hr
  rw [insert_pair hμ hcf hq hs (by linarith only [hsR, hR]) hG, insertAt,
    real_inner_smul_left, ← (unplace hμ hcf.1 x R).inner_map_map, unplace_place, hr,
    inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hR e).ne']

/-- The exterior readings simultaneously give the magnetic product in a
neighborhood of each point and a zero sum of inserted charge readings
in every Cartesian component. -/
theorem charge_sum {n k : ℕ} {y : Config 2 k} (hy : Function.Injective y)
    {J : Rank.Index (n+2) → Space μ} {Q : Rank.Index (n+1) → Space μ}
    (hJ : ∀ w, Odd.Conserved hμ hcf.1 ((n:ℝ)+3) (Rank.slice J w))
    (hχ : Odd.Cutoff χ) (hu : Mode hcf.1 Δ u)
    (hm : ∀ v, Mode hcf.1 (Δ + ((n+1:ℕ):ℝ)) (Q v))
    (hrec : ∀ {s : ℝ}, 0 < s → s ≤ 1/1024 → ∀ v,
      Records (Q v) (fun G => Rank.constantFlux hμ hcf.1 ((n:ℝ)+3) J s χ u G v)) :
    ∃ (s R : ℝ) (H : Fin k → Ambient μ), 0 < s ∧ s < R ∧
      (∀ i j, i ≠ j → 4 * (s + s) < radius (y i - y j)) ∧
      (∀ i, H i ∈ localSpace μ (outsideAt (y i) R)) ∧
      (∀ i, ∀ x : Point 2, ⟪insertAt hμ hcf.1 Δ u x s, H i⟫ =
        ∫ ω, ∏ j, insertAt hμ hcf.1 Δ u ((Function.update y i x) j) s ω ∂μ.toMeasure) ∧
      ∀ v, (∑ i, ⟪insertAt hμ hcf.1 (Δ + ((n+1:ℕ):ℝ)) (Q v) (y i) s, H i⟫) = 0 := by
  obtain ⟨R, hR, h⟩ := EvenCurrent.magnetic_partition hμ hcf hχ hu hy
  obtain ⟨s, hs, hsR, hsep, H, hH, hread, hsum⟩ := h.exists
  refine ⟨s, R, H, hs, by linarith only [hsR, hR], hsep, hH, hread, fun v => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl ?_)
    (hsum ((n:ℝ)+3) (by linarith only [Nat.cast_nonneg (α := ℝ) n])
      _ (hJ (Fin.tail v)) (v 0))
  intro i _
  exact record_at hμ hcf (hJ (Fin.tail v)) hχ (v 0)
    (by rw [Nat.cast_succ]; ring) (hm v) (fun h₁ h₂ => hrec h₁ h₂ v) hR hs hsR (hH i)

end StressTensor.IsingIII.EvenCurrent
end
