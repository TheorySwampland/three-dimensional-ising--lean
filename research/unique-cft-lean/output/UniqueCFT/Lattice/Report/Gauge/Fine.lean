module

public import UniqueCFT.Lattice.Report.Gauge.Isolation
public import UniqueCFT.Lattice.Report.Critical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A sufficiently small central region has a uniformly small covariance
with every exterior likelihood. The inner reading may be signed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open Filter MeasureTheory Mixing QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.BoxHit (density)
open scoped Classical Topology

variable {ε a r : ℝ} {d : ℕ}

private theorem radius_scale (ha : 0 < a) (hr : 0 < r) (hd : (d : ℝ)*r ≤ 1/4) :
    d * Annulus.radius r a ≤ Annulus.radius (1/4) a := by
  change d * Annulus.radius r a ≤ ⌊(1/4:ℝ)/a⌋₊
  rw [Nat.le_floor_iff (by positivity),Nat.cast_mul,
    le_div_iff₀' ha,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (Annulus.scaled_radius ha hr).2 (Nat.cast_nonneg _)).trans hd

theorem exists_fine (ν : CriticalState) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ ∀ᶠ D : ℕ in atTop, ∀ (z : Site) (T : Finset Site)
      (F G : SpinConfiguration → ℝ),
      SpinLocal (translate (D • z) (Annulus.core ρ (D : ℝ)⁻¹)) F →
      SpinLocal T G → Disjoint T (Seam.cell D z) → (∀ σ, 0 ≤ G σ) →
      |(∫ σ, F σ * G σ ∂ν.val.toMeasure) -
        (∫ σ, F σ ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure)| ≤
        ε * (∫ σ, |F σ| ∂ν.val.toMeasure) * (∫ σ, G σ ∂ν.val.toMeasure) := by
  obtain ⟨b,C,hb,hC,h⟩ := exists_exterior_crossRatio ν
  obtain ⟨k,_,hh⟩ := exists_density_cost_le_half ν (C / ε)
  let d := max b k
  have hd : (2 : ℝ) ≤ d := by exact_mod_cast hb.trans (le_max_left b k)
  have hp : 0 < (d : ℝ) := by linarith only [hd]
  let ρ := (1/4)/(d : ℝ)
  have hr : 0 < ρ := by unfold ρ; positivity
  have hr' : ρ < 1/2 := (div_lt_iff₀ hp).mpr (by linarith only [hd])
  have heq : (d : ℝ) * ρ ≤ 1/4 := (mul_div_cancel₀ _ hp.ne').le
  have hlim : Tendsto (fun D : ℕ => (D : ℝ)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  refine ⟨ρ,hr,hr',?_⟩
  filter_upwards [eventually_gt_atTop 0,
      ((Annulus.radius_diverges hr).comp hlim).eventually (eventually_gt_atTop 0)]
    with D hD hw z T F G hf hg ht hq
  let n := Annulus.radius ρ (D : ℝ)⁻¹
  have hn : 0 < n := hw
  have ho := radius_scale (show 0 < (D : ℝ)⁻¹ by positivity) hr heq
  have hs := hh n (d*n) hn (Nat.mul_le_mul_right _ (le_max_right b k))
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hs
  have hc : C * Real.sqrt (density ν (d*n) / density ν n) ≤ ε := by linarith only [hs,he]
  have h₀ := critical_covariance h hC.le hn (Nat.mul_le_mul_right n (le_max_left b k))
    (o := D • z) (T := T) (S := translate (D • z) (Annulus.core ρ (D : ℝ)⁻¹))
    (fun _ hi => Annulus.mem_core.mp (mem_translate.mp hi))
    (fun _ hj => ho.trans (cell_clearance hD (by norm_num) (by norm_num) ht hj)) hf hg
  have hG : (∫ σ, |G σ| ∂ν.val.toMeasure) = ∫ σ, G σ ∂ν.val.toMeasure :=
    integral_congr_ae (.of_forall fun σ => abs_of_nonneg (hq σ))
  rw [hG] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (integral_nonneg (fun _ => abs_nonneg _))) (integral_nonneg hq))

end UniqueCFT.Report.Gauge
end
