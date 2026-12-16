module

public import UniqueCFT.Entropy.Pulse.Short.Budget
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dyadic costs when the smallest width moves towards zero.
Advancing the minimum scale by one step gives a new small-scale term
and one quarter of the preceding scaled sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Short

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open Filter Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R : ℝ}

def error (R : ℝ) (G : ℝ → ℝ) (n : ℕ) :=
  16/(2*R) * (1/2^n) * ∑' j : ℕ, G ((2*R)/2^n*2^j)/2^j

def tail (R : ℝ) (G : ℝ → ℝ) (n : ℕ) (L : ℝ) :=
  ∑' j : ℕ, if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j) else 0

private theorem contraction {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g) (h : ∀ n, f (n+1) = g (n+1) + f n/4) :
    Summable f := by
  refine summable_of_sum_range_le hf (c := 2 * (f 0 + ∑' i, g i)) ?_
  intro n
  have he : ∑ i ∈ Finset.range n, f (i+1) =
      (∑ i ∈ Finset.range n, g (i+1)) + (∑ i ∈ Finset.range n, f i)/4 := by
    simp only [h, Finset.sum_add_distrib, Finset.sum_div]
  have h₁ := Finset.sum_range_succ' f n
  rw [Finset.sum_range_succ, he] at h₁
  have h₂ := Finset.sum_range_succ' g n
  have h₃ := hs.sum_le_tsum (Finset.range (n+1)) (fun i _ => hg i)
  rw [h₂] at h₃
  linarith only [h₁, h₃, hf n, hg 0, hf 0, (show 0 ≤ ∑' i, g i from tsum_nonneg hg)]

namespace Budget

variable [TopologicalSpace.SeparableSpace H] {r : RailSchedule N Ω R}
    {v : Vacuum Ω} {G : ℝ → ℝ} (b : Budget r v G)

include b

theorem sum (n : ℕ) : Summable (fun j : ℕ => G ((2*R)/2^n*2^j)/2^j) := by
  refine (summable_nat_add_iff n).mp ?_
  refine (b.large.mul_left (1/2^n)).congr fun j => ?_
  rw [pow_add, show 2*R/2^n*(2^j*2^n) = 2*R*2^j by field_simp]
  field_simp

theorem error_tendsto : Tendsto (error R G) atTop (𝓝 0) := by
  let f (n : ℕ) := 1/2^n * ∑' j : ℕ, G ((2*R)/2^n*2^j)/2^j
  have hf : ∀ n : ℕ, 0 ≤ f n := fun n =>
    mul_nonneg (by positivity) (tsum_nonneg fun j => div_nonneg (b.nonneg _) (by positivity))
  have hs : Summable f := by
    apply contraction hf (fun n => div_nonneg (b.nonneg _) (by positivity)) b.small
    intro n
    have hstep (j : ℕ) :
        G ((2*R)/2^(n+1)*2^(j+1))/2^(j+1) = (1/2) * (G ((2*R)/2^n*2^j)/2^j) := by
      rw [pow_succ, pow_succ, show 2*R/(2^n*2)*(2^j*2) = 2*R/2^n*2^j by field_simp]
      field_simp
    unfold f
    rw [(b.sum (n+1)).tsum_eq_zero_add]
    simp only [hstep, pow_zero, div_one, mul_one]
    rw [tsum_mul_left, pow_succ]
    field_simp
    ring
  have ht := hs.tendsto_atTop_zero.const_mul (16/(2*R))
  rw [mul_zero] at ht
  exact ht.congr fun _ => (mul_assoc _ _ _).symm

private theorem term_le (hR : 0 < R) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) (j : ℕ) :
    (if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j) else 0) ≤
      L / ((2*R)*2^n) * (G ((2*R)/2^n*2^j)/2^j) := by
  have hg := b.nonneg ((2*R)/2^n*2^j)
  split
  · rename_i h
    have hj := (le_div_iff₀' (by positivity : 0 < 2*R*2^n)).mpr h
    exact (mul_div_cancel₀ _ (by positivity : (2:ℝ)^j ≠ 0)).symm.le.trans
      (mul_le_mul_of_nonneg_right hj (by positivity))
  · positivity

theorem tail_summable (hR : 0 < R) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    Summable (fun j : ℕ => if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j) else 0) :=
  Summable.of_nonneg_of_le (fun _ => ite_nonneg (b.nonneg _) le_rfl)
    (b.term_le hR n hL) ((b.sum n).mul_left _)

theorem tail_bound (hR : 0 < R) (n : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    tail R G n L ≤ L / ((2*R)*2^n) * ∑' j : ℕ, G ((2*R)/2^n*2^j)/2^j := by
  unfold tail
  rw [← tsum_mul_left]
  exact (b.tail_summable hR n hL).tsum_le_tsum (b.term_le hR n hL) ((b.sum n).mul_left _)

theorem tail_tendsto (hR : 0 < R) (n : ℕ) :
    Tendsto (fun L : ℝ => tail R G n L / L) atTop (𝓝 0) := by
  let f := fun (L : ℝ) (j : ℕ) =>
    (if (2*R)*2^n*2^j ≤ L then G ((2*R)/2^n*2^j) else 0) / L
  let d := fun j : ℕ => ((2*R)*2^n)⁻¹ * (G ((2*R)/2^n*2^j)/2^j)
  have hd : Summable d := (b.sum n).mul_left _
  have ht (j) : Tendsto (fun L => f L j) atTop (𝓝 0) := by
    refine ((tendsto_const_nhds (x := G ((2*R)/2^n*2^j))).div_atTop tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop ((2*R)*2^n*2^j)] with L hl
    simp only [f, ite_eq_left hl, id_eq]
  have hu : ∀ᶠ L in atTop, ∀ j, ‖f L j‖ ≤ d j := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hl
    intro j
    have he : 0 ≤ f L j := div_nonneg (ite_nonneg (b.nonneg _) le_rfl) hl.le
    rw [Real.norm_of_nonneg he]
    unfold f
    rw [div_le_iff₀ hl]
    exact (b.term_le hR n hl.le j).trans_eq (by unfold d; ring)
  have h := tendsto_tsum_of_dominated_convergence (f := f) (g := fun _ => (0 : ℝ)) hd ht hu
  rw [tsum_zero] at h
  apply h.congr
  intro L
  unfold f tail
  simp only [div_eq_mul_inv, tsum_mul_right]

end Budget

end UniqueCFT.Entropy.Pulse.Short
end
