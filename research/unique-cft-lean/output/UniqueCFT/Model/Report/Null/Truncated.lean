module

public import UniqueCFT.Model.Report.Null.BaseMode
public import UniqueCFT.Conformal.Radial.ShellPartial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! To obtain a prescribed polynomial rate for the resampled
observable, only the sphere coordinates at or below that order
need to vanish. The radius and the exterior record are arbitrary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Radial
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {Y : Type} [Fintype Y] {K : Kernel Y} {R Δ : ℝ} {a : Y}
    {f : ℕ → (Site → Y) → ℝ} {b : ℕ → ℝ}

private theorem shell_finite
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2)
    (hb : ∀ j x, |f j x| ≤ b j)
    (hs : ∀ p : ℕ, Summable (fun j : ℕ => (1+(j:ℝ))^p * b j)) (N : ℕ)
    (hz : ∀ d ∈ Set.Icc (0:ℝ) N, HasCoordinate hcf.1 d
      (∑' j, readField μ hL a (box j) (f j)) 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 0 < k → ∀ᵐ X ∂μ.toMeasure,
      (1+(k:ℝ))^N * |((sphereAt μ 0 ((k:ℝ)/2)).starProjection
        (∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j))) X| ≤ C := by
  let u := fun j => readField μ hL a (box j) (f j)
  let r := fun j : ℕ => 10*((j:ℝ)+1)
  have hp (j : ℕ) : 1 ≤ r j := by unfold r; linarith only [Nat.cast_nonneg (α := ℝ) j]
  have hm : Summable (fun j => r j^N * ‖u j‖) := by
    simpa only [r,u,mul_pow,add_comm (1:ℝ),mul_assoc] using
      (readField_summable μ hL a hb hs N).mul_left (10^N)
  obtain ⟨B,hB,h⟩ := shell_partial hμ hcf N
  let M := B * ∑' j, r j^N * ‖u j‖
  have hM : 0 ≤ M := mul_nonneg hB (tsum_nonneg fun j =>
    mul_nonneg (pow_nonneg (zero_le_one.trans (hp j)) N) (norm_nonneg _))
  refine ⟨8^N*M,by positivity,?_⟩
  intro k hk
  have hlo (j : ℕ) (hj : j < k/40) : r j ≤ (k:ℝ)/4 := by
    have hle : (j+1)*40 ≤ k := by omega
    have he : ((j:ℝ)+1)*40 ≤ k := by exact_mod_cast hle
    unfold r
    linarith
  have hhi (j : ℕ) (hj : k/40 ≤ j) : (k:ℝ)/4 ≤ r j := by
    have hle : k ≤ (j+1)*40 := by omega
    have he : (k:ℝ) ≤ ((j:ℝ)+1)*40 := by exact_mod_cast hle
    unfold r
    linarith
  have hu := h hp (fun j => readField_box μ hL hr a j (f j)) hm
    (fun d hd he => hz d ⟨hd,he⟩) (k/40) ((k:ℝ)/4) (by positivity) hlo hhi
  rw [show 2*((k:ℝ)/4) = (k:ℝ)/2 by ring] at hu
  filter_upwards [hu] with X hx
  apply (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ (1+(k:ℝ))^N)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hM
  rw [← div_eq_mul_inv,← div_pow]
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith)) _

variable [TopologicalSpace Y] [DiscreteTopology Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {Q : Site → (Site → Y) → Law Y}

theorem resample_finite
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (hl : Lawful (table μ hL) Q a)
    (F : ↥(localized Y)) (N : ℕ)
    (hz : ∀ d ∈ Set.Icc (0:ℝ) N, radialRead hμ hcf hL hr a d F = 0) :
    ∃ C : ℝ, ∀ k : ℕ, ∀ x, (1+(k:ℝ))^N * |resample Q a (box k) F.val x| ≤ C := by
  let _ : Nonempty Y := ⟨a⟩
  let f := fun j => slice a j F
  obtain ⟨b,hs,hb⟩ := slice_bound a F
  have hh (d : ℝ) (hd : d ∈ Set.Icc (0:ℝ) N) : HasCoordinate hcf.1 d
      (∑' j, readField μ hL a (box j) (f j)) 0 := by
    have he := reading_spec hcf.1 d (read hμ hcf hL hr a F)
    have hu := hz d hd
    unfold radialRead at hu
    rw [LinearMap.comp_apply] at hu
    rw [hu] at he
    exact he
  obtain ⟨C,hC,h⟩ := shell_finite hμ hcf hL hr hb hs N hh
  have hc := localized_continuous F.property
  have hi (j) : Reads (box j) (f j) := slice_reads a j F
  let B := 41^N * ∑' j : ℕ, (1+(j:ℝ))^N * b j
  refine ⟨B+C,?_⟩
  intro k x
  apply le_of_tendsto (((hl.limit hc (box k) x).abs).const_mul _)
  filter_upwards with m
  let O := box m \ box k
  have ho : Disjoint O (box k) := Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2
  have hp : 0 < (1+(k:ℝ))^N := by positivity
  have ht : (1+(k:ℝ))^N * |fixedMean (table μ hL) O x (truncation f k)| ≤ C := by
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simpa [fixedMean,truncation] using hC
    have hy : (∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j)) ∈
        localSpace μ (insideAt 0 ((k:ℝ)/2)) :=
      Submodule.sum_mem _ (fun _ hj => early_local μ hL hr a f hj)
    rw [truncation_mean μ hL hr a hi ho x,mean_shell hμ hcf hL hr hk ho x hy,
      ← le_div_iff₀' hp]
    exact mean_bound hL _ _ ((h k hk).mono fun _ hX => (le_div_iff₀' hp).mpr hX)
  have htail : |fixedMean (table μ hL) O x (fun y => F.val y - truncation f k y)| ≤
      B/(1+(k:ℝ))^N := by
    refine fixedMean_bound fun y _ => (le_div_iff₀' hp).mpr ?_
    exact ((slice_sum a F y).tsum_eq ▸ rapid_tail hb hs N k y)
  rw [fixedMean,integral_sub (integrable_reading _ hc).integrableOn
    (integrable_reading _ (truncation_reads hi k).continuous).integrableOn,sub_div] at htail
  have hu (z w : ℝ) : |z| ≤ |z-w| + |w| :=
    by simpa only [sub_add_cancel] using abs_add_le (z-w) w
  refine (mul_le_mul_of_nonneg_left
    (hu _ (fixedMean (table μ hL) O x (truncation f k))) hp.le).trans ?_
  rw [mul_add]
  exact add_le_add ((le_div_iff₀' hp).mp htail) ht

end UniqueCFT.Report.Null
end
