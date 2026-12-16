module

public import UniqueCFT.Conformal.Radial.Sum
public import UniqueCFT.Conformal.Radial.Base
public import UniqueCFT.Conformal.Radial.Spectrum
public import UniqueCFT.Conformal.Radial.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite nondecaying exponential expansion on a geometric sequence
of periodic grids. The set of bases is common to all insertions.
Compactness, the spectral gap and line regularity are derived from
the field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.LocalFunctional

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Filter
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ ρ : ℝ} {b : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (h : LocalFunctional μ F ρ)
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem expansion (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b) :
    ∃ Λ : Finset ℝ, (∀ z ∈ Λ, 1 ≤ z) ∧ ∀ w : ℕ → Space μ, Decays w →
      ∃ c : ℝ → F, Tendsto (fun n : ℕ => h.table hμ hcf.1 (b^n) w -
        ∑ z ∈ Λ, (z^n) • c z) atTop (𝓝 0) := by
  obtain ⟨M⟩ := lowModes hμ hcf
  have hr : 0 < ρ/5 := by positivity
  obtain ⟨A⟩ := h.averages hμ hcf hp (S_contDiffOn hμ hcf) hr (by linarith) M
  refine ⟨M.bases b,M.bases_one hb,fun w hw => ?_⟩
  exact M.reindex hb (A.table_limit hcf hr (by linarith only [hρ]) hw)

theorem expansion_of_table (hρ : 0 < ρ) (hp : h.Periodic hμ) (hb : 1 < b)
    {X : Type*} (G : X → ℕ → F)
    (hG : ∀ x, ∃ w : ℕ → Space μ, Decays w ∧
      Tendsto (fun n : ℕ => G x n - h.table hμ hcf.1 (b^n) w) atTop (𝓝 0)) :
    ∃ Λ : Finset ℝ, (∀ z ∈ Λ, 1 ≤ z) ∧ ∀ x, ∃ c : ℝ → F,
      Tendsto (fun n : ℕ => G x n - ∑ z ∈ Λ, (z^n) • c z) atTop (𝓝 0) := by
  obtain ⟨Λ,hΛ,hv⟩ := h.expansion hμ hcf hρ hp hb
  refine ⟨Λ,hΛ,fun x => ?_⟩
  obtain ⟨w,hw,hx⟩ := hG x
  obtain ⟨c,hc⟩ := hv w hw
  exact ⟨c,by simpa only [sub_add_sub_cancel,add_zero] using hx.add hc⟩

end UniqueCFT.Radial.LocalFunctional
end
