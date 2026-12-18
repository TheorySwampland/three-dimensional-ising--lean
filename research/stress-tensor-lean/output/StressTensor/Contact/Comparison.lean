module

public import StressTensor.Contact.Slot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! At every strictly positive physical cutoff, the calibrated shell
comparison can be paired with the entire exterior magnetic polynomial.
Its bounded second moment is uniform in the translated packet. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Mirror (forecast Inside Q Q_pair reading_norm_sq reading_ae)
open StressTensor.Unit (Cell Approximation Channel)
open StressTensor.Measurement (shear_symmetric shear_trace symmetricProbe symmetricProbe_symm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ : ℝ}
    {m n t : ℕ} {R M a Z d l ω δ τ u : ℝ} {w : Fin m → Site → ℝ}
    {c : Control ν ℓ m R M} {A : Tensor} {P : Tensor → Cell}
    {F G H : Observable} {U S T : Finset Site} {p : Filter ℝ}

theorem forecast_inner (ν : CriticalState) (hF : SpinLocal U F) (hH : SpinLocal T H)
    (hi : Inside u U) (he : ∀ i ∈ T, ⌊u⌋₊ < latticeRadius i) :
    ⟪forecast ν hF u, Mirror.reading ν hH⟫ = ∫ σ, F σ * H σ ∂ν.val.toMeasure := by
  rw [forecast,L2.inner_def]
  refine Eq.trans ?_ (Q_pair ν hF hH hi he)
  apply integral_congr_ae
  filter_upwards [reading_ae ν hH] with σ hσ
  rw [hσ,Real.inner_apply]

theorem Sample.exterior_pair (h : Sample c a Z n w A)
    (hF : SpinLocal U F) (hG : SpinLocal S G)
    (hi : Inside u U) (hj : Inside u S) (ht : ⌊u⌋₊ < t) :
    |readingCut ν F w n t - readingCut ν G w n t| ≤
      ‖forecast ν hF u - forecast ν hG u‖ * c.product 1 := by
  have hg : Between w n t t (fun i => leg (w i) t n) :=
    fun _ => ⟨t,le_rfl,le_rfl,rfl⟩
  have he : ∀ i ∈ band t n, ⌊u⌋₊ < latticeRadius i :=
    fun i hi' => ht.trans_le (band_far _ _ i hi')
  have hp := h.product_bound hg Finset.univ (by decide : 0 < 1) (by decide)
  have hH := hg.product_local Finset.univ
  have hm : ‖Mirror.reading ν hH‖ ≤ c.product 1 :=
    le_of_sq_le_sq ((reading_norm_sq ν hH).le.trans hp.square) hp.nonneg
  rw [readingCut,readingCut,← forecast_inner ν hF hH hi he,← forecast_inner ν hG hH hj he,
    ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hm (norm_nonneg _))

theorem channel_test (j : Channel) :
    j.polarization.IsSymm ∧ j.polarization.trace = 0 := by
  cases j with
  | bond => exact ⟨shear_symmetric,shear_trace⟩
  | face =>
    refine ⟨symmetricProbe_symm 1,?_⟩
    norm_num [Channel.polarization,symmetricProbe,Matrix.trace,Fin.sum_univ_three,
      Matrix.single_apply]

theorem slot_comparison (h : IsMagneticCFTLimit ν z μ W Δ)
    (hb : PredictionBound ν ℓ) (hd : 0 < d) (hc : Approximation ν P ℓ d)
    (hr : Unit.Regime l ω δ τ)
    (hp : (P A).Size ν l ω) (hs : A.IsSymm) (ht : A.trace = 0)
    (hρ : ∀ᶠ ρ in p, 0 < ρ) :
    Small ν z (P A).value (fun _ => source ℓ A) truncated truncated p := by
  intro m D M hD hM ε hε
  obtain ⟨c⟩ := control hb m hD hM
  filter_upwards [hρ] with ρ hρ'
  have hu : 0 < ρ/2 := by positivity
  have hlim : Tendsto (fun S : ℝ => S^3 * ‖(P A).exterior ν S (ρ/2*S) -
      forecast ν ((template_cubic ℓ).local_contract A) (ρ/2*S)‖) atTop (𝓝 0) := by
    simpa only [one_smul] using (hc A hs ht).scaled (S := fun S => S) hd hu
      ((eventually_ge_atTop 0).mono fun _ hs' => ⟨le_rfl,by linarith only [hs']⟩)
  have he := hlim.mul_const (c.product 1)
  rw [zero_mul] at he
  have hx := tendsto_inv_nhdsGT_zero.eventually (he.eventually_le_const hε)
  have hi := tendsto_inv_nhdsGT_zero.eventually (hp.sublinear hr hu)
  have hj := (tendsto_inv_nhdsGT_zero.const_mul_atTop hu).eventually (eventually_ge_atTop 1)
  filter_upwards [samples h c,hx,hi,hj] with a hm hx' hi' hj' n hn hn' w hw
  have ha := hw.mesh
  have ht' : ⌊ρ/2 * a⁻¹⌋₊ < ⌈ρ/a⌉₊ := by
    have hh : (⌊ρ/2 * a⁻¹⌋₊:ℝ) < (⌈ρ/a⌉₊:ℝ) := by
      refine lt_of_le_of_lt (Nat.floor_le (by positivity)) (lt_of_lt_of_le ?_ (Nat.le_ceil _))
      rw [div_eq_mul_inv ρ a]
      exact mul_lt_mul_of_pos_right (by linarith only [hρ']) (by positivity)
    exact_mod_cast hh
  have hh := (hm n hn hn' w hw).exterior_pair ((P A).support a⁻¹)
    ((template_cubic ℓ).local_contract A) ((Cell.inside_box _).mono hi')
    (Cell.inside_one.mono hj') ht'
  refine hh.trans ?_
  rw [mul_comm ε,← div_le_iff₀' (by positivity : 0 < a^3),div_eq_mul_inv,
    mul_comm _ (a^3)⁻¹,← inv_pow,← mul_assoc]
  exact hx'

end StressTensor.Contact
end
