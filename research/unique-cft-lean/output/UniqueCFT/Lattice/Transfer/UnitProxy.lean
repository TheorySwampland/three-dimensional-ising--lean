module

public import UniqueCFT.Lattice.Transfer.LocalProxy
import Mathlib.Tactic.Positivity

/-!
# Normalized lattice and field tests on the common magnetic sample
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Filter Entropy Entropy.Kosaki Mixing
open Coupling (law)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace Classical

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Z : Realization ν p a μ}
    {A H : ℕ → Finset Site} {D : ℕ → Site → Prop}
    {F G : ℕ → SpinConfiguration → ℝ} {K L ε : ℝ}
    {v x : Lp ℝ 2 μ.toMeasure}

def ApproxProxy (ν : CriticalState) (A : ℕ → Finset Site) (D : ℕ → Site → Prop)
    (F : ℕ → SpinConfiguration → ℝ) (K : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ProxyFor ν (A n) (D n) (F n) K δ

def normalize (K : ℝ) (F : ℕ → SpinConfiguration → ℝ) (n : ℕ) (τ : SpinConfiguration) :=
  K⁻¹ * F n τ

theorem normalize_le {u : ℝ} (hK : 0 < K) (h : |u| ≤ K) : |K⁻¹ * u| ≤ 1 := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK, mul_one]
  exact h

theorem ApproxProxy.normalize (h : ApproxProxy ν A D F K) (hK : 0 < K) :
    ApproxProxy ν A D (normalize K F) 1 := by
  intro δ hδ
  filter_upwards [h (K * δ) (mul_pos hK hδ)] with n hn
  obtain ⟨W, hw, hb, hp⟩ := hn
  refine ⟨fun σ => K⁻¹ * W σ, fun σ τ he => congrArg (K⁻¹ * ·) (hw σ τ he),
    fun σ => normalize_le hK (hb σ), ?_⟩
  intro T hT g lg bg
  simp only [Transfer.normalize, mul_assoc, integral_const_mul]
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hK), inv_mul_le_iff₀ hK]
  exact hp T hT g lg bg

theorem ApproxProxy.unit_tests (h : ApproxProxy ν A D F 1)
    (he : 0 < ε) (hr : ∀ᶠ n in atTop, ∀ i ∈ H n, D n i)
    (lg : ∀ n, SpinLocal (H n) (G n)) (hg : ∀ n τ, |G n τ| ≤ 1) :
    ∃ W : ℕ → SpinConfiguration → ℝ, (∀ n, SpinLocal (A n) (W n)) ∧
      (∀ n σ, |W n σ| ≤ 1) ∧ ∀ᶠ n in atTop,
        |(∫ σ, F n σ * G n σ ∂ν.val.toMeasure) - ∫ σ, W n σ * G n σ ∂ν.val.toMeasure| ≤ ε := by
  have hf (n : ℕ) : ∃ W : SpinConfiguration → ℝ, SpinLocal (A n) W ∧
      (∀ σ, |W σ| ≤ 1) ∧
      (ProxyFor ν (A n) (D n) (F n) 1 ε → (∀ i ∈ H n, D n i) →
        |(∫ σ, F n σ * G n σ ∂ν.val.toMeasure) - ∫ σ, W σ * G n σ ∂ν.val.toMeasure| ≤ ε) := by
    by_cases hs : ProxyFor ν (A n) (D n) (F n) 1 ε
    · obtain ⟨W, hw, hb, hp⟩ := hs
      exact ⟨W, hw, hb, fun _ ht => hp _ ht _ (lg n) (hg n)⟩
    exact ⟨fun _ => 0, fun _ _ _ => rfl, by simp, fun h' => (hs h').elim⟩
  choose W hw hb hp using hf
  exact ⟨W, hw, hb, ((h _ he).and hr).mono fun n hn => hp n hn.1 hn.2⟩

/-- A moving lattice reading converges in the L² space of the coupling. -/
def Samples (Z : Realization ν p a μ) (F : ℕ → SpinConfiguration → ℝ)
    (v : Lp ℝ 2 μ.toMeasure) : Prop :=
  (∀ n, Measurable (F n)) ∧ ∃ u : ℕ → Lp ℝ 2 (law μ), Tendsto u atTop (𝓝 (bulkMap μ v)) ∧
    ∀ n, u n =ᵐ[law μ] fun ω => F n (Z.spin n ω)

theorem Samples.normalize (h : Samples Z F v) (K : ℝ) :
    Samples Z (normalize K F) (K⁻¹ • v) := by
  obtain ⟨hm, u, ht, hu⟩ := h
  refine ⟨fun n => measurable_const.mul (hm n), fun n => K⁻¹ • u n, ?_, ?_⟩
  · rw [map_smul]
    exact ht.const_smul _
  intro n
  filter_upwards [Lp.coeFn_smul K⁻¹ (u n), hu n] with ω h₁ h₂
  rw [h₁, Pi.smul_apply, h₂]
  rfl

theorem Samples.pairing (hf : Samples Z F v) (hg : Samples Z G x) :
    Tendsto (fun n => ∫ σ, F n σ * G n σ ∂ν.val.toMeasure) atTop (𝓝 ⟪v,x⟫) := by
  obtain ⟨mf, u, ht, hu⟩ := hf
  obtain ⟨mg, w, hs, hw⟩ := hg
  have h := ht.inner (𝕜 := ℝ) hs
  rw [LinearIsometry.inner_map_map] at h
  exact h.congr fun n => inner_of_sample (Z.measure n) (mf n) (mg n) (hu n) (hw n)

end UniqueCFT.Transfer
end
