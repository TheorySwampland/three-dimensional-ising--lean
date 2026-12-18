module

public import StressTensor.Kernel.Layer
import Mathlib.Tactic.Linarith

/-! A shell at a moving radius. Single-layer record spaces need not be
nested. The conditional-expectation tower on interior readings gives the
Pythagorean identity needed for simultaneous comparison of three shells. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter MeasureTheory Metric Submodule QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki UniqueCFT.Mixing
open UniqueCFT.Transfer UniqueCFT.Coupling
open scoped Topology RealInnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem residual_energy {P : Submodule ℝ H} [P.HasOrthogonalProjection]
    {v w : H} (he : P.starProjection v = w) : dist v w ^ 2 + ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
  subst w
  have h := norm_add_sq_real (v - P.starProjection v) (P.starProjection v)
  rw [sub_add_cancel, starProjection_inner_eq_zero v _ (P.starProjection_apply_mem v),
    mul_zero, add_zero] at h
  rw [dist_eq_norm]
  exact h.symm

private theorem compare_three {P Q : Submodule ℝ H}
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] {u v w : H}
    (hu : P.starProjection u = v) (hv : Q.starProjection v = w) (hw : Q.starProjection u = w) :
    dist v w ≤ dist u w := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  linarith only [residual_energy hu, residual_energy hv, residual_energy hw, sq_nonneg (dist u v)]

omit [InnerProductSpace ℝ H] in
/-- A deterministic moving-argument criterion, allowing an eventual
comparison for each fixed pair of bracketing radii. -/
theorem limit_of_shell_comparison {F : ℝ → ℕ → H} {G : ℝ → H} {b t : ℝ}
    (hbt : b < t) (hc : ContinuousAt G t)
    (hf : ∀ s : ℝ, b < s → Tendsto (F s) atTop (𝓝 (G s)))
    (hd : ∀ l h : ℝ, b < l → l < t → t < h →
      ∀ᶠ n in atTop, ∀ s, l ≤ s → s ≤ h → dist (F s n) (F h n) ≤ dist (F l n) (F h n))
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => F (s n) n) atTop (𝓝 (G t)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 8 := by positivity
  have hn : ∀ᶠ v in 𝓝 t, dist (G v) (G t) < ε / 8 :=
    Metric.tendsto_nhds.mp hc.tendsto _ he
  obtain ⟨l, hl, hlt, hd₁⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (a := t) (s := Set.Iio t))).and (((eventually_gt_nhds hbt).and hn).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨h, hh, hd₂⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
    (a := t) (s := Set.Ioi t))).and (hn.filter_mono nhdsWithin_le_nhds)).exists
  have hlow : l < t := hl
  have hhigh : t < h := hh
  filter_upwards [hd l h hlt hlow hhigh, hs.eventually_const_le hlow, hs.eventually_le_const hhigh,
    Metric.tendsto_nhds.mp (hf l hlt) _ he,
    Metric.tendsto_nhds.mp (hf h (hbt.trans hhigh)) _ he] with n h₀ h₁ h₂ h₃ h₄
  have a := dist_triangle (F l n) (G l) (G t)
  have b' := dist_triangle (F h n) (G h) (G t)
  have c := dist_triangle_right (F l n) (F h n) (G t)
  have d := dist_triangle (F (s n) n) (F h n) (G t)
  linarith only [a,b',c,d,h₀ _ h₁ h₂,h₃,h₄,hd₁,hd₂,hε]

end

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {o : ℕ → Site} {b l m t : ℝ} {n : ℕ} {v : Lp ℝ 2 (law μ)}

private theorem absorb (r : Realization ν p a μ)
    (hv : v ∈ spinSpace (r.measure n) (inner a o b n)) (hl : b ≤ l) (ht : l ≤ t) :
    forecast r o t n (forecast r o l n v) = forecast r o t n v := by
  obtain ⟨f, hf⟩ := recordSpace_read (measurable_record (r.measure n) (inner a o b n)) _ hv
  have hlocal : SpinLocal (inner a o b n) (f ∘ readPattern (inner a o b n)) :=
    fun σ τ h => congrArg f (reads_pattern _ σ τ h)
  refine tower r o ht hlocal hf fun i hi => mem_inner.mpr ((mem_inner.mp hi).trans ?_)
  exact Nat.floor_mono (div_le_div_of_nonneg_right hl (r.limit.1.1 n).le)

theorem shell_comparison (r : Realization ν p a μ)
    (hv : v ∈ spinSpace (r.measure n) (inner a o b n))
    (hl : b ≤ l) (hm : l ≤ m) (ht : m ≤ t) :
    dist (forecast r o m n v) (forecast r o t n v) ≤
      dist (forecast r o l n v) (forecast r o t n v) :=
  compare_three (absorb r hv hl hm) (absorb r hv (hl.trans hm) ht)
    (absorb r hv hl (hm.trans ht))

end StressTensor.Kernel
end
