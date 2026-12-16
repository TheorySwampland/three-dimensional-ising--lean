module

public import UniqueCFT.Conformal.Probe.Endpoint
public import UniqueCFT.Conformal.Probe.Density
public import UniqueCFT.Conformal.Probe.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The velocity factor in an estimate on motion of the sampling points
survives multiplication by a bounded, varying magnetic weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Filter Observation.Collision

variable {X ι : Type*} [MeasurableSpace X]
  {B Ω : ι → Type*} [∀ i, MeasurableSpace (B i)] [∀ i, Fintype (Ω i)]
  {l : Filter ι} {ρ : ∀ i, Measure (B i)}
  {μ : Measure X} [IsFiniteMeasure μ] {p : ∀ i, B i → Ω i → ℝ}
  {ξ : ∀ i, Ω i → X → ℝ} {g : X → ℝ → X} {u v : ι → X → ℝ}
  {n : ℕ} {a : ι → ℝ} {H W A r : ℝ}

private theorem profile_cost (hw : 1 ≤ W) (hr : 0 ≤ r) (ha : 0 ≤ A) (n : ℕ) (H : ℝ) :
    2 * (H * (2 * W) ^ n) ^ 2 * (r ^ n * n.factorial) +
      2 * (W ^ n) ^ 2 * (A * H ^ 2 * r ^ n * n.factorial) ≤
    (2 * (1 + A)) * H ^ 2 * ((2 * W) ^ 2 * r) ^ n * n.factorial := by
  have hw' := zero_le_one.trans hw
  have hb : (W ^ n) ^ 2 ≤ ((2 * W) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hw' (by linarith) n) 2
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
    (show 0 ≤ A * H ^ 2 * r ^ n * n.factorial by positivity)
  refine (add_le_add le_rfl h₁).trans_eq ?_
  rw [mul_pow ((2 * W) ^ 2), pow_right_comm (2 * W) 2 n]
  ring

/-- No common realization of the random kernels across meshes is
needed, only the scalar upper limit of their squared displacements. -/
theorem eventually_profile_le (hw : 1 ≤ W) (hh : 0 ≤ H) (ha : 0 ≤ A) (hr : 0 ≤ r)
    (hu : ∀ᶠ i in l, ∀ᵐ x ∂μ, |u i x| ≤ W) (hv : ∀ᶠ i in l, ∀ᵐ x ∂μ, |v i x| ≤ W)
    (hd : ∀ᶠ i in l, ∀ᵐ x ∂μ, |u i x - v i x| ≤ H)
    (he : ∀ᶠ i in l, Coefficient ((ρ i).prod (locations μ n))
      (difference (p i) (p i) (profile (ξ i) g (u i) 0) (profile (ξ i) g (v i) 1) n) (a i))
    (h₀ : ∀ᶠ i in l,
      MemLp (fun z => kernel (p i) (ξ i) n z.1 (positions g z.2 0)) 2
        ((ρ i).prod (locations μ n)) ∧
      (∫ z, kernel (p i) (ξ i) n z.1 (positions g z.2 0) ^ 2
        ∂(ρ i).prod (locations μ n)) ≤ r ^ n * n.factorial)
    (hi : ∀ᶠ i in l, MemLp (displacement (kernel (p i) (ξ i) n) (positions g)) 2
      ((ρ i).prod (locations μ n)))
    (he' : ∀ c > A * H ^ 2 * r ^ n * n.factorial,
      ∀ᶠ i in l, (∫ z, displacement (kernel (p i) (ξ i) n) (positions g) z ^ 2
        ∂(ρ i).prod (locations μ n)) ≤ c)
    (c : ℝ) (hc : (2 * (1 + A)) * H ^ 2 * ((2 * W) ^ 2 * r) ^ n * n.factorial < c) :
    ∀ᶠ i in l, a i ≤ c := by
  let U := 2 * (H * (2 * W) ^ n) ^ 2 * (r ^ n * n.factorial)
  let V := 2 * (W ^ n) ^ 2
  have hV : 0 < V := by unfold V; have h := zero_lt_one.trans_le hw; positivity
  have hcut : A * H ^ 2 * r ^ n * n.factorial < (c - U) / V := by
    rw [lt_div_iff₀ hV, mul_comm _ V]
    exact lt_sub_iff_add_lt'.mpr ((profile_cost hw hr ha n H).trans_lt hc)
  filter_upwards [he, h₀, hi, he' _ hcut, hu, hv, hd] with i hi₁ hi₂ hi₃ hi₄ hui hvi hdi
  have heval {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
      ∀ᵐ z ∂(ρ i).prod (locations μ n), ∀ j, P (z.2 j) := by
    apply Measure.quasiMeasurePreserving_snd.ae (p := fun z : Fin n → X => ∀ j, P (z j))
    exact ae_all_iff.mpr fun j =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => μ) (i := j)).eventually h
  rw [hi₁.eq]
  refine (integral_weighted_difference hw hh (heval hui) (heval hvi) (heval hdi)
    hi₂.1 hi₃).trans ?_
  have hu' := mul_le_mul_of_nonneg_left hi₂.2
    (show 0 ≤ 2 * (H * (2 * W) ^ n) ^ 2 by positivity)
  have hv' := (le_div_iff₀ hV).mp hi₄
  rw [mul_comm _ V] at hv'
  exact (add_le_add hu' hv').trans_eq (by unfold U; ring)

end UniqueCFT.Probe
end
