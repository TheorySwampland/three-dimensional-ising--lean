module

public import StressTensor.PrimaryShift.Slot
public import StressTensor.Joint.Envelope
public import StressTensor.Joint.Spacing

/-! Uniform boundedness of outer-shell products at fixed separated sites.
Each slot is paid for by its own first absolute moment on a smaller shell. -/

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
open IsingI.Harnack (radius_triangle radius_symm)
open StressTensor.Joint StressTensor.Contact
open scoped Topology

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {W : WightmanFamily 2} {Δ ρ : ℝ} {k m : ℕ} {a : ℕ → ℝ}

theorem slot_bound (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (ha : IsVanishingMesh a) (hρ : 0 < ρ) (A : Fin k → Tensor) (i : Fin k ⊕ Fin m) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ (p : Fin k → Site) (q : Fin m → Site)
      (σ : SpinConfiguration),
      |forecast ν (layer ρ (a n)) (Sum.elim p q i) (raw z ℓ (a n) p q A i) σ| ≤ C := by
  obtain ⟨b,K,hb',hK,hf⟩ := exists_forecast_envelope ν
  obtain ⟨r,hr,hscale⟩ := inner_layer ha hρ b (by omega)
  have hceil (t : ℝ) : ⌈r/t⌉₊ ≤ layer r t :=
    Nat.ceil_le.mpr (by rw [layer,Nat.cast_add,Nat.cast_one]; exact (Nat.lt_floor_add_one _).le)
  have hu (n : ℕ) (hn : 1 < layer r (a n) ∧ b * layer r (a n) ≤ layer ρ (a n))
      (p : Fin k → Site) (q : Fin m → Site) (σ : SpinConfiguration) :=
    hf _ _ _ hn.1 hn.2 _ (raw_local z ℓ (a n) p q A i) σ
  cases i with
  | inl i =>
    obtain ⟨D,hD,hstress⟩ := stress_forecast_bound hb hr (A i)
    refine ⟨K*D, by positivity, ?_⟩
    filter_upwards [hscale] with n hn p q σ
    exact (hu n hn p q σ).trans (mul_le_mul_of_nonneg_left
      (hstress _ (ha.1 n) _ hn.1 (hceil _) (p i)) hK.le)
  | inr i =>
    obtain ⟨D,hD,hmag⟩ := magnetic_forecast_bound h hr
    have hm : Tendsto a atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
    refine ⟨K*D, by positivity, ?_⟩
    filter_upwards [hscale, hm.eventually hmag] with n hn he p q σ
    exact (hu n hn p q σ).trans (mul_le_mul_of_nonneg_left
      (he _ hn.1 (hceil _) (q i)) hK.le)

def exterior (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ρ a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor)
    (σ : SpinConfiguration) : ℝ :=
  ∏ i, forecast ν (layer ρ a) (Sum.elim p q i) (raw z ℓ a p q A i) σ

def support (s : ℕ) (p : Fin k → Site) (q : Fin m → Site) :=
  Finset.univ.biUnion (fun i => shell (Sum.elim p q i) s)

theorem exterior_local (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ρ a : ℝ) (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    SpinLocal (support (layer ρ a) p q) (exterior ν z ℓ ρ a p q A) :=
  local_product Finset.univ (fun _ => forecast_local ν _ _ _)

theorem exterior_bound (h : IsMagneticCFTLimit ν z μ W Δ) (hb : PredictionBound ν ℓ)
    (ha : IsVanishingMesh a) (hρ : 0 < ρ) (m : ℕ) (A : Fin k → Tensor) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ (p : Fin k → Site) (q : Fin m → Site),
      size ν (exterior ν z ℓ ρ (a n) p q A) ≤ C := by
  choose C hC hc using slot_bound h hb ha hρ A (m := m)
  refine ⟨∏ i, C i, Finset.prod_pos fun i _ => hC i, ?_⟩
  filter_upwards [eventually_all.mpr hc] with n hn p q
  refine (integral_mono ((exterior_local ν z ℓ ρ (a n) p q A).abs.integrable ν.val)
    (integrable_const (∏ i, C i)) ?_).trans_eq (by simp)
  intro σ
  dsimp only [exterior]
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => hn i p q σ

variable {p : Fin k → Site} {q : Fin m → Site} {a₀ : ℝ} {s : ℕ}

structure Spaced (p : Fin k → Site) (q : Fin m → Site) (s : ℕ) : Prop where
  large : 1 < s
  gaps : ∀ i j, i ≠ j → 2 * s ≤ latticeRadius (Sum.elim p q i - Sum.elim p q j)
  zero : ∀ i, 2 * s ≤ latticeRadius (Sum.elim p q i)

theorem Spaced.outside (h : Spaced p q s) :
    ∀ w ∈ support s p q, s ≤ latticeRadius w := by
  intro w hw
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hw
  have ht := radius_triangle (Sum.elim p q i) w 0
  rw [radius_symm _ w, mem_shell.mp hi, sub_zero, sub_zero] at ht
  have := h.zero i
  omega

theorem Spaced.insert (h : Spaced p q (layer ρ a₀))
    (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (A : Fin k → Tensor)
    {U : Finset Site} {G : SpinConfiguration → ℝ} (hg : SpinLocal U G)
    (hu : ∀ w ∈ U, latticeRadius w ≤ layer ρ a₀) :
    (∫ σ, G σ * (∏ i, raw z ℓ a₀ p q A i σ) ∂ν.val.toMeasure) =
      ∫ σ, G σ * exterior ν z ℓ ρ a₀ p q A σ ∂ν.val.toMeasure := by
  refine replace_product ν h.large Finset.univ (Sum.elim p q) _
    (raw_local z ℓ a₀ p q A) hg ?_ (fun i _ j _ => h.gaps i j)
  intro i _ w hw
  have ht := radius_triangle (Sum.elim p q i) w 0
  rw [radius_symm _ w, sub_zero, sub_zero] at ht
  have := h.zero i
  have := hu w hw
  omega

theorem Spaced.expectation (h : Spaced p q (layer ρ a₀))
    (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (A : Fin k → Tensor) :
    latticeMoment ν z ℓ a₀ p q A = ∫ σ, exterior ν z ℓ ρ a₀ p q A σ ∂ν.val.toMeasure := by
  rw [lattice_eq]
  exact expectation_product ν h.large (Sum.elim p q) _ (raw_local z ℓ a₀ p q A) h.gaps

end StressTensor.PrimaryShift
end
