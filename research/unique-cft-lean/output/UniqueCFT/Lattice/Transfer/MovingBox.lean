module

public import UniqueCFT.Lattice.Mirror.Limit
public import UniqueCFT.Lattice.Mixing.Bounded
public import UniqueCFT.Lattice.Record.Reflection
public import UniqueCFT.Entropy.State
import Mathlib.Tactic.Linarith

/-!
# Varying local observations while exhausting Gibbs boxes

At each fixed mesh the observation support is finite. This permits
compactness of one common proxy for all far tests, with no estimate
depending on the number of tests or on the size of their supports.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open Filter MeasureTheory Entropy Mixing Record
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Topology

variable {S T : Finset Site} {F G : SpinConfiguration → ℝ} {C : ℝ}
    {f : ℕ → SpinConfiguration → ℝ} {φ : ℕ → ℕ}

/-- Subsequence selection on the finite alphabet of the small region. -/
theorem local_subsequence (hf : ∀ᶠ n in atTop, SpinLocal S (f n))
    (hb : ∀ᶠ n in atTop, ∀ σ, |f n σ| ≤ C) :
    ∃ (F : SpinConfiguration → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ SpinLocal S F ∧
      (∀ σ, |F σ| ≤ C) ∧ ∀ σ, Tendsto (fun n => f (φ n) σ) atTop (𝓝 (F σ)) := by
  let x (n : ℕ) (u : Pattern S) := f n (extendSpin S u)
  have hx : ∀ᶠ n in atTop, x n ∈ Set.Icc (fun _ => -C) (fun _ => C) := by
    filter_upwards [hb] with n hn
    exact ⟨fun u => (abs_le.mp (hn _)).1, fun u => (abs_le.mp (hn _)).2⟩
  obtain ⟨y, hy, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq' hx.frequently
  refine ⟨fun σ => y (readPattern S σ), φ, hφ, ?_, fun σ => abs_le.mpr
    ⟨hy.1 (readPattern S σ), hy.2 (readPattern S σ)⟩, ?_⟩
  · exact fun _ _ he => congrArg y (funext fun i => he i.val i.prop)
  intro σ
  refine (tendsto_pi_nhds.mp ht (readPattern S σ)).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hf] with n hn
  exact hn.factor σ

/-- Fixed support turns pointwise convergence into uniform convergence. -/
theorem local_uniform (hl : SpinLocal S F) (hf : ∀ᶠ n in atTop, SpinLocal S (f n))
    (ht : ∀ σ, Tendsto (fun n => f n σ) atTop (𝓝 (F σ)))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ σ, |f n σ - F σ| ≤ ε := by
  have h : ∀ᶠ n in atTop, ∀ u : Pattern S, |f n (extendSpin S u) - F (extendSpin S u)| < ε := by
    rw [eventually_all]
    intro u
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ht (extendSpin S u)) ε he
  filter_upwards [hf, h] with n hn hh σ
  have h' := hh (readPattern S σ)
  change |f n (extendSpin S (fun i : ↥S => σ i.val)) - F (extendSpin S (fun i : ↥S => σ i.val))| < ε at h'
  rw [hn.factor σ, hl.factor σ] at h'
  exact h'.le

def freeAverage (N : ℕ) (F : SpinConfiguration → ℝ) :=
  DSS.average (boxJ N) 0 (fun σ => F (extendSpin (box N) σ))

theorem moving_box_average (ν : CriticalState) (hφ : Tendsto φ atTop atTop)
    (hl : SpinLocal S F) (hf : ∀ᶠ n in atTop, SpinLocal S (f n))
    (ht : ∀ σ, Tendsto (fun n => f n σ) atTop (𝓝 (F σ))) :
    Tendsto (fun n => freeAverage (φ n) (f n)) atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) := by
  have hc : Tendsto (fun n => freeAverage (φ n) F) atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) :=
    (tendsto_box_average ν hl).comp hφ
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp hc _ (half_pos he),
    local_uniform hl hf ht (half_pos he)] with n h₁ h₂
  have h : dist (freeAverage (φ n) (f n)) (freeAverage (φ n) F) ≤ ε / 2 := by
    rw [Real.dist_eq, freeAverage, freeAverage, ← DSS.average_sub]
    exact average_bounded _ _ fun σ => h₂ _
  exact (dist_triangle _ (freeAverage (φ n) F) _).trans_lt (by linarith)

theorem moving_box_pair (ν : CriticalState) (hφ : Tendsto φ atTop atTop)
    (hl : SpinLocal S F) (hf : ∀ᶠ n in atTop, SpinLocal S (f n))
    (ht : ∀ σ, Tendsto (fun n => f n σ) atTop (𝓝 (F σ))) (lg : SpinLocal T G) :
    Tendsto (fun n => freeAverage (φ n) (fun σ => f n σ * G σ)) atTop
      (𝓝 (∫ σ, F σ * G σ ∂ν.val.toMeasure)) := by
  apply moving_box_average ν hφ (S := S ∪ T)
  · exact (hl.mono Finset.subset_union_left).mul (lg.mono Finset.subset_union_right)
  · exact hf.mono fun _ hn => (hn.mono Finset.subset_union_left).mul
      (lg.mono Finset.subset_union_right)
  · exact fun σ => (ht σ).mul_const _

/-- Jensen's inequality followed by the pointwise bound on the outer test. -/
theorem average_pair_le {V : Type*} [Fintype V] (J : V → V → ℝ) (g : V → ℝ)
    (u v : (V → Bool) → ℝ) (hv : ∀ σ, |v σ| ≤ 1) (hc : 0 ≤ C)
    (hu : DSS.average J g (fun σ => u σ ^ 2) ≤ C ^ 2) :
    |DSS.average J g (fun σ => u σ * v σ)| ≤ C := by
  let m := DSS.average J g (fun σ => u σ * v σ)
  have h : DSS.average J g (fun σ => (2*m) * (u σ * v σ) - m^2) ≤
      DSS.average J g (fun σ => u σ ^ 2) := by
    apply div_le_div_of_nonneg_right _ (DSS.part_pos _ _).le
    refine Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left ?_ (DSS.mass_pos _ _ _).le
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hv σ) 2
    rw [sq_abs, one_pow] at hh
    have ht := mul_le_mul_of_nonneg_left hh (sq_nonneg (u σ))
    nlinarith only [ht, sq_nonneg (m - u σ * v σ)]
  rw [DSS.average_sub, average_mul_scalar, DSS.average_const] at h
  change |m| ≤ C
  apply le_of_sq_le_sq _ hc
  rw [sq_abs]
  have h' : (2*m) * m - m^2 ≤ C^2 := h.trans hu
  linarith

end UniqueCFT.Transfer
end
