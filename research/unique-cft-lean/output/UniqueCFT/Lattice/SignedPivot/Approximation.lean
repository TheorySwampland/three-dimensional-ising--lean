module

public import UniqueCFT.Lattice.SignedPivot.Projection
public import UniqueCFT.Lattice.SignedPivot.Expansion
import UniqueCFT.Field.ProfileLimit
import Mathlib.Tactic.Positivity

/-! A fixed finite list of nonnegative magnetic probes suffices for
every bounded odd reading along a common extraction of either end.
The underlying state is the original infinite critical Gibbs measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open Report.Collar UniqueCFT.Transfer Entropy.Kosaki

variable {n : ℕ → ℕ} {x y z : ℝ}

variable {δ : ℝ}

theorem Expansion.replaces {w : Realization ν p (fun j => (n j : ℝ)⁻¹) μ}
    (h : Expansion w n δ) (hn : Tendsto n atTop atTop) :
    Replaces ν p n inner outer 2 3 δ ∧ Replaces ν p n outer inner (1/2) 1 δ := by
  have hp := hn.eventually (eventually_gt_atTop 0)
  constructor
  · refine ⟨h.m, h.K, h.g, h.positive, h.second, ?_⟩
    filter_upwards [h.estimate, hp] with j hj hpos
    intro F lf hf ho
    exact forward (f := h.g) hpos hj.1 hj.2.1 (h.y j)
      (fun i => positive_outer ν p hpos (h.second i)) lf hf ho
  refine ⟨h.m, h.K, h.f, h.positive, h.first, ?_⟩
  filter_upwards [h.estimate, hp] with j hj hpos
  intro F lf hf ho
  exact backward (f := h.f) hpos hj.1 hj.2.2 (h.x j)
    (fun i => positive_inner ν p hpos (h.first i)) lf hf ho

theorem readings_on_limit (w : Realization ν p (fun j => (n j : ℝ)⁻¹) μ)
    (hn : Tendsto n atTop atTop) (hd : 0 < δ) :
    Replaces ν p n inner outer 2 3 δ ∧ Replaces ν p n outer inner (1/2) 1 δ := by
  have hu : Physical (fun j => (n j : ℝ)⁻¹) n 1 := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
    exact (inv_mul_cancel₀ (by positivity : (n j : ℝ) ≠ 0)).symm
  obtain ⟨h⟩ := expansion_exists w hu hd
  exact h.replaces hn

theorem finite_readings (ν : CriticalState) (p : NormalizationTest) : FiniteReadings ν p := by
  intro n hn ε he
  let a j := (n j : ℝ)⁻¹
  have ha : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  obtain ⟨i, μ, hi, hμ⟩ := exists_subsequence_of_tendsto_mesh ν p a ha
  obtain ⟨k, hk, ⟨w⟩⟩ := exists_realization hμ
  exact ⟨i ∘ k, hi.comp hk, readings_on_limit (n := n ∘ (i ∘ k)) w
    (hn.comp (hi.comp hk).tendsto_atTop) he⟩

end UniqueCFT.SignedPivot
end
