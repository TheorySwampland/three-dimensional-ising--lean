module

public import UniqueCFT.Analysis.Scaling.Detect
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Tactic.Positivity

/-!
# Leading real dilation modes

For a finite expansion observed modulo decaying directions, normalization
by its largest base produces a convergent sequence in the original space.
Its limit is a continuous linear map even if the coefficients used to
give the expansion were chosen separately at each vector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Scaling

open Filter Finset
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A R : E →L[ℝ] E} {q : E →L[ℝ] F}
    {s : Finset ℝ} {r : ℝ}

def Expansion (s : Finset ℝ) (u : ℕ → F) (c : ℝ → F) : Prop :=
  Tendsto (fun n : ℕ => u n - ∑ t ∈ s, t^n • c t) atTop (𝓝 0)

theorem Expansion.erase {u : ℕ → F} {c : ℝ → F} (h : Expansion s u c) (hr : r ∈ s) :
    Expansion (s.erase r) (fun n => u n - r^n • c r) c := by
  refine h.congr fun n => ?_
  rw [sub_sub,add_sum_erase s (fun t => t^n • c t) hr]

theorem inverse_power {r : ℝ} (hr : 1 ≤ r) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => (r⁻¹)^n) atTop (𝓝 a) := by
  rcases hr.eq_or_lt with h|h
  · subst r
    exact ⟨1,by simp⟩
  exact ⟨0,tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (zero_le_one.trans hr)) (inv_lt_one_of_one_lt₀ h)⟩

theorem Expansion.leading {u : ℕ → F} {c : ℝ → F} (h : Expansion s u c)
    (hs : ∀ t ∈ s, 1 ≤ t) (hr : r ∈ s) (hm : ∀ t ∈ s, t ≤ r) :
    Tendsto (fun n : ℕ => (r⁻¹)^n • u n) atTop (𝓝 (c r)) := by
  have hp := zero_lt_one.trans_le (hs r hr)
  have hsmall (t : ℝ) (ht : t ∈ s.erase r) :
      Tendsto (fun n : ℕ => (r⁻¹)^n • (t^n • c t)) atTop (𝓝 0) := by
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have hu : r⁻¹ * t < 1 := by rw [inv_mul_eq_div,div_lt_one hp]; exact (hm t ht).lt_of_ne hne
    have hv := tendsto_pow_atTop_nhds_zero_of_lt_one
      (mul_nonneg (inv_nonneg.mpr hp.le) (zero_le_one.trans (hs t ht))) hu
    simpa only [zero_smul,mul_pow,smul_smul] using hv.smul_const (c t)
  obtain ⟨a,ha⟩ := inverse_power (hs r hr)
  have he := ((ha.smul (h.erase hr)).add (tendsto_finsetSum _ hsmall)).add
    (tendsto_const_nhds (x := c r))
  simp only [smul_zero,sum_const_zero,zero_add] at he
  refine he.congr fun n => ?_
  simp only [smul_sub,Finset.smul_sum,sub_add_cancel,smul_smul,← mul_pow, inv_mul_cancel₀ hp.ne',
    one_pow, one_smul]

variable [CompleteSpace E]

theorem lift_leading (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hr : 1 ≤ r) {x : E} {y : F}
    (hy : Tendsto (fun n : ℕ => (r⁻¹)^n • q ((A^n) x)) atTop (𝓝 y)) :
    ∃ z : E, Tendsto (fun n : ℕ => (r⁻¹)^n • (A^n) x) atTop (𝓝 z) ∧
      q z = y ∧ A z = r • z := by
  let B := r⁻¹ • A
  have hb : IsCompactOperator B := hA.smul (r⁻¹)
  have he (n : ℕ) (v : E) : (B^n) v = (r⁻¹)^n • (A^n) v := by
    rw [show B = r⁻¹ • A from rfl,smul_pow,smul_apply]
  have hk (v : E) (hv : q v = 0) : Tendsto (fun n : ℕ => (B^n) v) atTop (𝓝 0) := by
    obtain ⟨a,ha⟩ := inverse_power hr
    simpa only [he,smul_zero] using ha.smul (hq v hv)
  obtain ⟨z,hz,hu,hf⟩ := detect_limit hb hk (x := x) (y := y)
    (by simpa only [he,map_smul] using hy)
  refine ⟨z,by simpa only [he] using hz,hu,?_⟩
  exact (smul_inv_smul₀ (zero_lt_one.trans_le hr).ne' (A z)).symm.trans
    (congrArg (fun w => r • w) hf)

/-- A single bounded leading projection on the original real space. -/
theorem leading_operator (hA : IsCompactOperator A)
    (hq : ∀ v : E, q v = 0 → Tendsto (fun n : ℕ => (A^n) v) atTop (𝓝 0))
    (hs : ∀ t ∈ s, 1 ≤ t) (hr : r ∈ s) (hm : ∀ t ∈ s, t ≤ r)
    (hR : ∀ x, R (A x) = A (R x)) {c : E → ℝ → F}
    (he : ∀ x, Expansion s (fun n => q ((A^n) (R x))) (c x)) :
    ∃ P : E →L[ℝ] E, ∀ x, A (P x) = r • P x ∧ P (A x) = A (P x) ∧ q (P x) = c x r := by
  choose z hz hqz hf using fun x =>
    lift_leading hA hq (hs r hr) ((he x).leading hs hr hm)
  let T (n : ℕ) := ((r⁻¹)^n) • (A^n).comp R
  have hu : Tendsto (fun n x => T n x) atTop (𝓝 z) := tendsto_pi_nhds.mpr hz
  let P := continuousLinearMapOfTendsto T hu
  refine ⟨P, fun x => ⟨hf x,?_,hqz x⟩⟩
  refine tendsto_nhds_unique (hz (A x)) (((A.continuous.tendsto _).comp (hz x)).congr ?_)
  intro n
  rw [Function.comp_apply,map_smul,hR]
  exact congrArg (fun S : E →L[ℝ] E => (r⁻¹)^n • S (R x))
    ((pow_succ' A n).symm.trans (pow_succ A n))

end UniqueCFT.Scaling
end
