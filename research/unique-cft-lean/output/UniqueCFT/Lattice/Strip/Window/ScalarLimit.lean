module

public import UniqueCFT.Entropy.Transfer.Continuity
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Scalar convergence criteria for changing finite alphabets. The
uniform bound on a multiplier controls its action on arbitrary L²
vectors, even if the approximating vectors have no uniform bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Entropy.Transfer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u w : ℕ → Lp ℝ 2 μ} {x y : Lp ℝ 2 μ}

/-- Dominated almost sure convergence in the real Hilbert space. -/
theorem l2_of_ae {g : α → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |u n ω| ≤ |g ω|)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => u n ω) atTop (𝓝 (x ω))) :
    Tendsto u atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_sq_zero ?_ (fun _ => dist_nonneg)
  have hd := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => (u n ω - x ω) ^ 2) (f := fun _ => (0 : ℝ))
    (fun ω => 2 * (g ω ^ 2 + x ω ^ 2))
    (fun n => ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).pow 2)
    ((hg.integrable_sq.add (Lp.memLp x).integrable_sq).const_mul _)
  have hu (n) : ∀ᵐ ω ∂μ, ‖(u n ω - x ω) ^ 2‖ ≤ 2 * (g ω ^ 2 + x ω ^ 2) := by
    filter_upwards [hb n] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith only [sq_le_sq.mpr hω, sq_nonneg (u n ω + x ω)]
  have hv : ∀ᵐ ω ∂μ, Tendsto (fun n => (u n ω - x ω) ^ 2) atTop (𝓝 0) := by
    filter_upwards [ht] with ω hω
    simpa using (hω.sub_const (x ω)).pow 2
  rw [integral_zero] at hd
  refine (hd hu hv).congr fun n => ?_
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (u n) x] with ω hω
  simp only [hω, Pi.sub_apply, Real.inner_apply, sq]

/-- Products of converging vectors and bounded multipliers. -/
theorem l2_mul_of_ae {m : ℕ → α → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ n, AEStronglyMeasurable (m n) μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |m n ω| ≤ K) (hu : Tendsto u atTop (𝓝 x))
    (hw : ∀ n, w n =ᵐ[μ] fun ω => m n ω * u n ω)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => m n ω * x ω) atTop (𝓝 (y ω))) :
    Tendsto w atTop (𝓝 y) := by
  have hp (n) : MemLp (fun ω => m n ω * x ω) 2 μ := by
    apply ((Lp.memLp x).const_mul K).of_le ((hm n).mul (Lp.aestronglyMeasurable x))
    filter_upwards [hb n] with ω hω
    rw [Pi.mul_apply, norm_mul, norm_mul, Real.norm_eq_abs K, abs_of_nonneg hK,
      Real.norm_eq_abs (m n ω)]
    exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
  let v (n) := (hp n).toLp _
  have hv (n) : v n =ᵐ[μ] fun ω => m n ω * x ω := (hp n).coeFn_toLp
  have hv' : Tendsto v atTop (𝓝 y) := by
    apply l2_of_ae ((Lp.memLp x).const_mul K)
    · intro n
      filter_upwards [hb n, hv n] with ω hω h
      rw [h, abs_mul, abs_mul, abs_of_nonneg hK]
      exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)
    · filter_upwards [ht, ae_all_iff.mpr hv] with ω hω h
      exact hω.congr fun n => (h n).symm
  apply hv'.congr_dist
  have hlim := (tendsto_iff_dist_tendsto_zero.mp hu).const_mul K
  rw [mul_zero] at hlim
  refine squeeze_zero (fun n => dist_nonneg) ?_ hlim
  intro n
  rw [dist_eq_norm, dist_comm, dist_eq_norm, ← Real.norm_of_nonneg hK, ← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hb n, hv n, hw n, Lp.coeFn_sub (v n) (w n),
    Lp.coeFn_sub x (u n), Lp.coeFn_smul K (x - u n)] with ω hω h₁ h₂ h₃ h₄ h₅
  rw [h₃, h₅, Pi.smul_apply, h₄, Pi.sub_apply, Pi.sub_apply, h₁, h₂, ← mul_sub, norm_mul,
    norm_smul, Real.norm_eq_abs (m n ω), Real.norm_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)

/-- Uniformly bounded multipliers need only converge in measure.
An initial segment violating the uniform bound is harmless. -/
theorem l2_mul_of_measure {m : ℕ → α → ℝ} {g : α → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ n, AEStronglyMeasurable (m n) μ)
    (hb : ∀ᶠ n in atTop, ∀ᵐ ω ∂μ, |m n ω| ≤ K) (hu : Tendsto u atTop (𝓝 x))
    (hw : ∀ n, w n =ᵐ[μ] fun ω => m n ω * u n ω)
    (ht : TendstoInMeasure μ m atTop g) (hy : y =ᵐ[μ] fun ω => g ω * x ω) :
    Tendsto w atTop (𝓝 y) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra he
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp he).and_eventually hb)
  obtain ⟨ψ, hψ, hp⟩ := (ht.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  let k := φ ∘ ψ
  have hk : Tendsto k atTop atTop := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hv : Tendsto (w ∘ k) atTop (𝓝 y) := by
    refine l2_mul_of_ae hK (m := m ∘ k) (fun n => hm _)
      (fun n => (hbad (ψ n)).2) (hu.comp hk) (fun n => hw _) ?_
    filter_upwards [hp, hy] with ω hω h
    rw [h]
    exact hω.mul_const _
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hv ε hε).exists
  exact (hbad (ψ n)).1 hn

variable [IsFiniteMeasure μ] {A B : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Fintype (B n)]
    {T : ∀ n, A n → B n → ℝ} (D : ∀ n, Draw μ (T n))

theorem lift_of_ae (f : ∀ n, A n → B n → ℝ) {g : α → ℝ} (hg : MemLp g 2 μ)
    (hb : ∀ n, ∀ᵐ ω ∂μ, |f n ((D n).left ω) ((D n).right ω)| ≤ |g ω|)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => f n ((D n).left ω) ((D n).right ω)) atTop (𝓝 (x ω))) :
    Tendsto (fun n => (D n).lift (f n)) atTop (𝓝 x) := by
  apply l2_of_ae hg
  · intro n
    filter_upwards [hb n, (D n).lift_ae (f n)] with ω hω h
    rwa [h]
  · filter_upwards [ht, ae_all_iff.mpr (fun n => (D n).lift_ae (f n))] with ω hω h
    exact hω.congr fun n => (h n).symm

theorem lift_mul_of_ae (f m : ∀ n, A n → B n → ℝ)
    (hm : ∀ n a b, |m n a b| ≤ 1)
    (hf : Tendsto (fun n => (D n).lift (f n)) atTop (𝓝 x))
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => m n ((D n).left ω) ((D n).right ω) * x ω)
        atTop (𝓝 (y ω))) :
    Tendsto (fun n => (D n).lift (fun a b => m n a b * f n a b)) atTop (𝓝 y) := by
  refine l2_mul_of_ae zero_le_one
    (m := fun n ω => m n ((D n).left ω) ((D n).right ω))
    (fun n => ((D n).measurable _).aestronglyMeasurable)
    (fun n => .of_forall fun _ => hm n _ _) hf ?_ ht
  intro n
  filter_upwards [(D n).lift_ae (fun a b => m n a b * f n a b),
    (D n).lift_ae (f n)] with ω h₁ h₂
  rw [h₁, h₂]

end UniqueCFT.StripWindow
end
