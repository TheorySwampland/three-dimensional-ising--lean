module

public import StressTensor.PrimaryShift.Pair
public import StressTensor.Joint.Replace
public import StressTensor.Contact.Row
public import StressTensor.Magnetic
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import UniqueCFT.Observation.CellCovariance
import Mathlib.Tactic.Positivity

/-! First moments of normalized forecasts on one distant shell. The sign
of the forecast is itself a local exterior test, so no identity of versions
of translated conditional expectations is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Transfer (shell mem_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)
open StressTensor.Joint StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ a ρ : ℝ}
    {F : SpinConfiguration → ℝ} {p : Site} {s : ℕ}

theorem forecast_sign (ν : CriticalState) (hs : 1 < s) (hf : SpinLocal (stencil p) F) :
    ∃ H : SpinConfiguration → ℝ, SpinLocal (shell p s) H ∧
      (∀ σ, |H σ| = 1) ∧
      size ν (forecast ν s p F) = ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  let G := forecast ν s p F
  let H := fun σ => if 0 ≤ G σ then (1:ℝ) else -1
  have hl : SpinLocal (shell p s) H := by
    intro σ τ h
    unfold H G
    rw [forecast_local ν s p F σ τ h]
  refine ⟨H, hl, fun σ => by unfold H; split <;> simp, ?_⟩
  rw [← replace_one ν hs hf hl (fun _ h => (mem_shell.mp h).ge)]
  apply integral_congr_ae
  refine Eventually.of_forall fun σ => ?_
  change |G σ| = G σ * H σ
  unfold H
  split
  · next h => rw [abs_of_nonneg h, mul_one]
  · next h => rw [abs_of_neg (lt_of_not_ge h), mul_neg_one]

theorem stress_forecast_le (ν : CriticalState) (ℓ : ℝ × ℝ) (ha : 0 < a)
    (hs : 1 < s) (p : Site) (A : Tensor) {d : ℕ} (hd : d ≤ s) :
    size ν (forecast ν s p (stress ℓ a p A)) ≤ size ν (templatePrediction ν ℓ A d) / a^3 := by
  obtain ⟨H,hH,hsign,he⟩ := forecast_sign ν hs (stress_local ℓ a p A)
  have hlocal := (stress_local ℓ a p A).product hH
  have hshift := hlocal.integral_translate ν (-p)
  have hp (σ : SpinConfiguration) : latticeTensor ℓ (fun i => σ (i + -p)) p =
      latticeTensor ℓ σ 0 := by rw [← tensor_translate, add_neg_cancel]
  have ht := prediction_transfer ν ℓ A d (H := shiftReading (-p) H)
    (fun i hi => by
      rw [mem_translate, mem_shell, sub_neg_eq_add, add_sub_cancel_right] at hi
      exact hd.trans hi.ge) (hH.shift (-p))
  rw [he, ← hshift]
  simp only [shiftReading, stress, hp, contract_comm A, div_mul_eq_mul_div, integral_div]
  apply div_le_div_of_nonneg_right _ (pow_pos ha 3).le
  refine ht.symm.le.trans ?_
  apply (le_abs_self _).trans
  apply abs_integral_le_integral_abs.trans
  simp only [abs_mul, shiftReading, hsign, mul_one]
  exact le_rfl

theorem stress_forecast_bound (hb : PredictionBound ν ℓ) (hρ : 0 < ρ) (A : Tensor) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 0 < a → ∀ s : ℕ, 1 < s → ⌈ρ/a⌉₊ ≤ s → ∀ p : Site,
      size ν (forecast ν s p (stress ℓ a p A)) ≤ C := by
  obtain ⟨M, hM⟩ := (Set.finite_range (fun v : Fin 3 × Fin 3 => |A v.1 v.2|)).bddAbove
  have hm (i j) : |A i j| ≤ M := hM (Set.mem_range_self (i,j))
  obtain ⟨D,hD,hd⟩ := hb.physical hρ ((abs_nonneg _).trans (hm 0 0))
  refine ⟨Real.sqrt D, Real.sqrt_pos.mpr hD, ?_⟩
  intro a ha s hs hscale p
  refine (stress_forecast_le ν ℓ ha hs p A hscale).trans ((div_le_iff₀ (pow_pos ha 3)).mpr ?_)
  have hloc := prediction_support ν ℓ A ⌈ρ/a⌉₊ (Nat.succ_pos _) (Nat.le_succ _)
  refine UniqueCFT.Observation.integral_abs_le_of_sq
    (hloc.memLp_two ν.val) (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt hD.le]
  exact hd a ha A hm

theorem magnetic_forecast_le (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (a : ℝ) (hs : 1 < s) (p : Site) {K : ℝ}
    (hK : ∀ σ, |Spin.predicted ν s p σ| ≤ K * arm ν s) :
    size ν (forecast ν s p (magnetic z a p)) ≤ (z a : ℝ) * (K * arm ν s) := by
  obtain ⟨H,hH,hsign,he⟩ := forecast_sign ν hs (magnetic_local z a p)
  rw [he]
  simp only [magnetic, mul_assoc, integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (z a).property.le
  rw [← Spin.predict_one ν (show 0 < s by omega) p hH (fun _ h => (mem_shell.mp h).ge)]
  refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
  simp only [abs_mul, hsign, mul_one]
  exact (integral_mono ((Spin.predicted_local ν s p).abs.integrable ν.val)
    (integrable_const (K * arm ν s)) hK).trans_eq (by simp)

theorem magnetic_forecast_bound (h : IsMagneticCFTLimit ν z μ W Δ) (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s : ℕ, 1 < s → ⌈ρ/a⌉₊ ≤ s → ∀ p : Site,
      size ν (forecast ν s p (magnetic z a p)) ≤ C := by
  obtain ⟨b,K,hb,hK,hk⟩ := Spin.predicted_bound ν
  have ht := (axial_limit h.1.1 h.2.1.nonzero h.2.2.1 hρ (v := fun _ => ρ) tendsto_const_nhds).sqrt
  have hu : Tendsto (fun a : ℝ => (z a : ℝ)*arm ν ⌊ρ/a⌋₊) (𝓝[>] 0)
      (𝓝 (Real.sqrt (ρ^(-2*Δ)))) := by
    refine ht.congr fun a => ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (z a).property.le]
    rfl
  have hf : Tendsto (fun a : ℝ => ⌊ρ/a⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (show Tendsto (fun a : ℝ => ρ / a) (𝓝[>] 0) atTop by
      simpa only [div_eq_mul_inv] using (tendsto_inv_nhdsGT_zero.const_mul_atTop hρ))
  refine ⟨K * (Real.sqrt (ρ^(-2*Δ))+1), by positivity, ?_⟩
  filter_upwards [hu.eventually_le_const (lt_add_one _), hf.eventually (eventually_ge_atTop b)]
    with a ha hb' s hs hr p
  have hle := (Nat.floor_le_ceil (ρ/a)).trans hr
  refine (magnetic_forecast_le ν z a hs p (hk s (hb'.trans hle) p)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (arm_anti ν hle) (z a).property.le).trans ha) hK.le

end StressTensor.PrimaryShift
end
