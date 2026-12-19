module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform one-dimensional complex extension of a real analytic
function near a point. Only the distinguished line parameter becomes
complex. The transverse offset remains real. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Line

open Filter Metric
open scoped Topology NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def term (p : FormalMultilinearSeries ℝ E ℂ) (e y : E) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ s : Finset (Fin n),
    (∏ i, if i ∈ s then z else 1) * p n (s.piecewise (fun _ => e) (fun _ => y))

private theorem term_real (p : FormalMultilinearSeries ℝ E ℂ) (e y : E) (n : ℕ) (t : ℝ) :
    term p e y n t = p n (fun _ => t • e + y) := by
  rw [term,show (fun _ : Fin n => t • e + y) =
    (fun _ => t • e) + (fun _ => y) from rfl,(p n).map_add_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : s.piecewise (fun _ => t • e) (fun _ => y) =
      fun i => (if i ∈ s then t else 1) • (s.piecewise (fun _ => e) (fun _ => y) i) := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise,hi]
  rw [he,(p n).map_smul_univ, ← Complex.coe_smul, Complex.ofReal_prod,smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hi]

private theorem term_holo (p : FormalMultilinearSeries ℝ E ℂ) (e y : E) (n : ℕ) :
    Differentiable ℂ (term p e y n) := by
  apply Differentiable.fun_sum
  intro s _
  refine Differentiable.mul ?_ (differentiable_const _)
  apply Differentiable.fun_finsetProd
  intro i _
  by_cases hi : i ∈ s
  · simp only [ite_eq_left hi]
    exact differentiable_id
  simp only [ite_eq_right hi]
  exact differentiable_const _

private theorem term_bound (p : FormalMultilinearSeries ℝ E ℂ)
    {e y : E} (he : ‖e‖ ≤ 1) {r : ℝ} (hy : ‖y‖ ≤ r) {z : ℂ} (hz : ‖z‖ ≤ r) (n : ℕ) :
    ‖term p e y n z‖ ≤ ‖p n‖ * (2*r)^n := by
  have hb (s : Finset (Fin n)) :
      ‖(∏ i, if i ∈ s then z else 1) * p n (s.piecewise (fun _ => e) (fun _ => y))‖ ≤
      ‖p n‖ * r ^ n := by
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left ((p n).le_opNorm _) (norm_nonneg _)).trans ?_
    rw [mul_left_comm, norm_prod, ← Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [← Fin.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    intro i _
    by_cases hi : i ∈ s
    · simp only [ite_eq_left hi,Finset.piecewise]
      exact (mul_le_of_le_one_right (norm_nonneg _) he).trans hz
    simpa [Finset.piecewise,hi] using hy
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun s _ => hb s)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

private theorem term_continuous (p : FormalMultilinearSeries ℝ E ℂ) (e : E) (n : ℕ) (z : ℂ) :
    Continuous (fun y => term p e y n z) := by
  apply continuous_finsetSum
  intro s _
  have h : Continuous (fun y : E => s.piecewise (fun _ => e) (fun _ => y)) := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simp only [Finset.piecewise,ite_eq_left hi]
      exact continuous_const
    simp only [Finset.piecewise,ite_eq_right hi]
    exact continuous_id
  exact continuous_const.mul ((p n).coe_continuous.comp h)

/-- A single continuous family of bounded complex extensions is
available on a neighborhood of the centre. -/
theorem local_family {f : E → ℂ} {x e : E} (hf : AnalyticAt ℝ f x) (he : ‖e‖ ≤ 1) :
    ∃ (δ M : ℝ) (H : ℂ → E → ℂ), 0 < δ ∧ 0 ≤ M ∧
      (∀ z, ‖z‖ < δ → ContinuousOn (H z) (ball 0 δ)) ∧
      ∀ y : E, ‖y‖ < δ → DifferentiableOn ℂ (fun z => H z y) (ball 0 δ) ∧
      (∀ z, ‖z‖ < δ → ‖H z y‖ ≤ M) ∧
      ∀ t : ℝ, |t| < δ → H t y = f (x + (t • e + y)) := by
  obtain ⟨p,r,hp⟩ := hf
  obtain ⟨a,ha,ha'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let δ := (a : ℝ) / 2
  have hδ : 0 < δ := half_pos (NNReal.coe_pos.mpr (ENNReal.coe_pos.mp ha))
  let m := fun n => ‖p n‖ * (a : ℝ) ^ n
  have hm : Summable m := p.summable_norm_mul_pow (ha'.trans_le hp.r_le)
  have hb (y : E) (hy : ‖y‖ < δ) (n : ℕ) (z : ℂ) (hz : ‖z‖ < δ) : ‖term p e y n z‖ ≤ m n := by
    simpa only [m,δ,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0),two_mul,add_halves] using
      term_bound p he hy.le hz.le n
  refine ⟨δ,∑' n, m n,fun z y => ∑' n, term p e y n z,hδ,
    tsum_nonneg (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg a.2 _)),?_,?_⟩
  · intro z hz
    exact continuousOn_tsum (fun n => (term_continuous p e n z).continuousOn) hm
      (fun n y hy => hb y (mem_ball_zero_iff.mp hy) n z hz)
  intro y hy
  refine ⟨Complex.differentiableOn_tsum_of_summable_norm hm
      (fun n => (term_holo p e y n).differentiableOn) isOpen_ball
      (fun n z hz => hb y hy n z (by simpa [mem_ball] using hz)),?_,?_⟩
  · intro z hz
    have hs : Summable (fun n => ‖term p e y n z‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb y hy n z hz) hm
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => hb y hy n z hz) hm)
  intro t ht
  have ht' : ‖t • e + y‖ < a := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul,Real.norm_eq_abs]
    have := (mul_le_of_le_one_right (abs_nonneg t) he).trans_lt ht
    unfold δ at this hy
    linarith only [this,hy]
  have hmem : t • e + y ∈ Metric.eball (0 : E) r := by
    refine mem_eball_zero_iff.mpr (lt_trans ?_ ha')
    exact ENNReal.coe_lt_coe.mpr (show ‖t • e + y‖₊ < a from ht')
  simp only [term_real]
  exact (hp.hasSum hmem).tsum_eq

/-- The radius and bound are common to all parallel lines with small
real offset. The continuations are constructed from one Taylor series. -/
theorem uniform_extension {f : E → ℂ} {x e : E} (hf : AnalyticAt ℝ f x) (he : ‖e‖ ≤ 1) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 ≤ M ∧ ∀ y : E, ‖y‖ < δ → ∃ H : ℂ → ℂ,
      DifferentiableOn ℂ H (ball 0 δ) ∧ (∀ z, ‖z‖ < δ → ‖H z‖ ≤ M) ∧
      ∀ t : ℝ, |t| < δ → H t = f (x + (t • e + y)) := by
  obtain ⟨δ,M,H,hδ,hM,_,hH⟩ := local_family hf he
  exact ⟨δ,M,hδ,hM,fun y hy => ⟨fun z => H z y,hH y hy⟩⟩

end StressTensor.IsingIII.WardCharge.Observable.Local.Line
end
