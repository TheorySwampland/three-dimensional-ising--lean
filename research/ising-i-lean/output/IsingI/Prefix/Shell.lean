module

public import IsingI.BubbleDefinition
public import NonGaussianQFT.Grid.Tight
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.RatioPoint
import NonGaussianQFT.Sliding.Actual

/-! Vanishing double-vacuum escape probabilities in the absence of a uniform
bubble bound. The sliding infrared estimate propagates small normalized
susceptibility at a single radius to the entire exterior of that radius. -/

@[expose] public section
noncomputable section
namespace IsingI.Prefix

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

/-- The only decay input used to pass from finite domains to the infinite
surviving correlation. The marks may be any fixed finite set. -/
def VanishingShell (ν : CriticalState) : Prop :=
  ∀ W : Finset Site,
    Tendsto (fun m => ∑ w ∈ W, ∑ z ∈ susceptibilityShell (m + 1),
      spinCorrelation ν (z - w) ^ 2) atTop (𝓝 0)

private theorem radius_le_sub_add (z w : Site) :
    latticeRadius z ≤ latticeRadius (z - w) + latticeRadius w := by
  refine Finset.sup_le_iff.mpr fun i hi => ?_
  have h₁ : (z i - w i).natAbs ≤ latticeRadius (z - w) :=
    Finset.le_sup (f := fun j => ((z - w) j).natAbs) hi
  have h₂ : (w i).natAbs ≤ latticeRadius w :=
    Finset.le_sup (f := fun j => (w j).natAbs) hi
  omega

/-- Quadratic shell cardinality cancels the squared inverse-distance bound. -/
private theorem shell_le (ν : CriticalState) (w : Site) (m : ℕ)
    (hw : 2 * latticeRadius w ≤ m) {B : ℝ}
    (hb : ∀ z ∈ susceptibilityShell (m + 1),
      (latticeRadius (z - w) : ℝ) * spinCorrelation ν (z - w) ≤ B) :
    (∑ z ∈ susceptibilityShell (m + 1), spinCorrelation ν (z - w) ^ 2) ≤
      104 * B ^ 2 := by
  let n := ((m + 1 : ℕ) : ℝ)
  have hn : 1 ≤ n := Nat.one_le_cast.mpr (Nat.succ_pos _)
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hc : ((susceptibilityShell (m + 1)).card : ℝ) ≤ 26 * n ^ 2 := by
    rw [card_susceptibilityShell_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    norm_num only [Nat.cast_ofNat]
    change 24 * n ^ 2 + 2 ≤ 26 * n ^ 2
    linarith only [one_le_pow₀ (n := 2) hn]
  calc
    _ ≤ ∑ _z ∈ susceptibilityShell (m + 1), (2 * B / n) ^ 2 := by
      refine Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (ν.spinCorrelation_nonneg _) ?_ _
      have hr := mem_susceptibilityShell_succ_iff.mp hz
      have ht := radius_le_sub_add z w
      have hdist : n ≤ 2 * (latticeRadius (z - w) : ℝ) := by
        unfold n
        exact_mod_cast (show m + 1 ≤ 2 * latticeRadius (z - w) by omega)
      rw [le_div_iff₀ hn₀, mul_comm]
      refine (mul_le_mul_of_nonneg_right hdist (ν.spinCorrelation_nonneg _)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb z hz) (by norm_num)
    _ = ((susceptibilityShell (m + 1)).card : ℝ) * (2 * B / n) ^ 2 := by simp
    _ ≤ (26 * n ^ 2) * (2 * B / n) ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = 104 * B ^ 2 := by field_simp; ring

/-- The infrared bound with base radius one pays a constant per shell. -/
theorem exists_linear_bubble_bound (ν : CriticalState) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤ C * (n : ℝ) := by
  obtain ⟨K, hK, h⟩ := ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  let B := K * (boxSusceptibility ν 1 / ((1 : ℕ) : ℝ) ^ 2)
  have hs (m : ℕ) : (∑ z ∈ susceptibilityShell (m + 1), spinCorrelation ν z ^ 2) ≤
      104 * B ^ 2 := by
    have h₀ : latticeRadius (0 : Site) = 0 := latticeRadius_eq_zero.mpr rfl
    simpa only [sub_zero] using shell_le ν 0 m (by simp [h₀]) (B := B) (fun z hz =>
      h 1 one_pos _ (by rw [sub_zero, mem_susceptibilityShell_succ_iff.mp hz]; omega))
  have hb (n : ℕ) : (∑ x ∈ box n, spinCorrelation ν x ^ 2) ≤
      1 + (104 * B ^ 2) * (n : ℝ) := by
    induction n with
    | zero =>
      have h₀ : box 0 = {0} := by
        ext x
        simp [mem_box_iff_latticeRadius_le, latticeRadius_eq_zero]
      simp [h₀, spinCorrelation_zero]
    | succ n ih =>
      have hsub : box n ⊆ box (n + 1) := fun _ hx =>
        mem_box_iff_latticeRadius_le.mpr
          ((mem_box_iff_latticeRadius_le.mp hx).trans (Nat.le_succ _))
      have hh := hs n
      rw [susceptibilityShell, Nat.add_sub_cancel] at hh
      rw [← Finset.sum_sdiff hsub, Nat.cast_succ]
      linarith only [hh, ih]
  refine ⟨1 + 104 * B ^ 2, by positivity, fun n hn => (hb n).trans ?_⟩
  linarith only [show (1 : ℝ) ≤ n by exact_mod_cast hn]

/-- If the inverse-area susceptibility stayed bounded below, the linear
bubble bound would already imply the desired uniform comparison. -/
theorem exists_small_ratio (ν : CriticalState) (h : ¬ UniformBubble ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 2 ≤ n ∧ boxSusceptibility ν n / (n : ℝ) ^ 2 < ε := by
  obtain ⟨C, hC, hb⟩ := exists_linear_bubble_bound ν
  by_contra! hlo
  refine h ⟨C / ε ^ 2, by positivity, fun n hn => ?_⟩
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hχ := (le_div_iff₀ (by positivity)).mp (hlo n hn)
  calc
    _ ≤ C * (n : ℝ) := hb n (by omega)
    _ = C / ε ^ 2 * (ε * (n : ℝ) ^ 2) ^ 2 / (n : ℝ) ^ 3 := by field_simp
    _ ≤ _ := by gcongr

/-- The exterior estimate makes every sufficiently distant shell small,
including after translation by any fixed base site. -/
theorem vanishingShell (ν : CriticalState) (h : ¬ UniformBubble ν) : VanishingShell ν := by
  obtain ⟨K, hK, ho⟩ := ν.selectionMMS.exists_spinCorrelation_outer ν.selectionSlidingInfrared
  have hw (w : Site) :
      Tendsto (fun m => ∑ z ∈ susceptibilityShell (m + 1), spinCorrelation ν (z - w) ^ 2)
        atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
      hb.trans_le (Finset.sum_nonneg fun _ _ => sq_nonneg _), fun ε hε => ?_⟩
    obtain ⟨R, hR, hr⟩ := exists_small_ratio ν h
      (show 0 < Real.sqrt (ε / 104) / K by positivity)
    have hsmall := (lt_div_iff₀' hK).mp hr
    have hχ := ν.boxSusceptibility_pos R
    have hsq := pow_lt_pow_left₀ hsmall (by positivity) (by decide : 2 ≠ 0)
    rw [Real.sq_sqrt (by positivity)] at hsq
    filter_upwards [eventually_ge_atTop (R + 2 * latticeRadius w)] with m hm
    refine lt_of_le_of_lt (shell_le ν w m (by omega) (fun z hz =>
      ho R (by omega) _ ?_)) (by linarith only [hsq])
    have ht := radius_le_sub_add z w
    have he := mem_susceptibilityShell_succ_iff.mp hz
    omega
  intro W
  simpa using tendsto_finsetSum W fun w _ => hw w

end IsingI.Prefix
end
