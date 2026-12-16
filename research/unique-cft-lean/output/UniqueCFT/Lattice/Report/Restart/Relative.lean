module

public import UniqueCFT.Lattice.Report.Restart.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Forgetting the original report, with the two gains expressed in
the common physical unit. The estimate holds throughout a fixed
interval of relative gains, uniformly over the two fine instruments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {D B ε α : ℝ} {W V : Allowed P s}

def transformed (W : Allowed P s) (n : ℕ) (f : RealTest) (α : ℝ) (σ : SpinConfiguration) :=
  output (laws W n σ) P.menu.mark (weights n f) (α * factor W n)

theorem transformed_eq (W : Allowed P s) (n : ℕ) (f : RealTest) (α : ℝ)
    (σ : SpinConfiguration) :
    transformed W n f α σ = ((entries W.copies n).kernel σ).mean
      (fun x => profile ((α * W.referenceGain n) * U n f P.menu.mark x)) := by
  unfold transformed output
  change (Law.array (laws W n σ)).mean _ = (Law.array (laws W n σ)).mean _
  apply congrArg (Law.array (laws W n σ)).mean
  funext x
  simp only [factor,weights,U,div_eq_mul_inv,mul_assoc]

theorem transformed_local (W : Allowed P s) (n : ℕ) (f : RealTest) (α : ℝ) :
    SpinLocal (entries W.copies n).sites (transformed W n f α) := by
  simp_rw [funext (transformed_eq W n f α)]
  exact (entries W.copies n).mean_local _

def noiseCost (B M : ℝ) (n : ℕ) :=
  (2*B)^2 * (2*M)^2 / (n:ℝ) + (12 * (2*B)^2 * M^2)^2 / (n:ℝ)^2

theorem noiseCost_limit (B M : ℝ) : Tendsto (noiseCost B M) atTop (𝓝 0) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hu := tendsto_const_nhds.div_atTop ht (a := (2*B)^2*(2*M)^2)
  have hv := tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp ht)
    (a := (12*(2*B)^2*M^2)^2)
  have h := hu.add hv
  rw [zero_add] at h
  exact h

theorem FactorControl.pointwise (c : FactorControl P n B) (f : RealTest)
    (h : Close W V D) (hd : 0 < D) (ha : |α| ≤ 2) (σ : SpinConfiguration) :
    (transformed W n f α σ - transformed V n f α σ)^2 ≤ 2 * (
      ((2*B)^2 * (2*supBound f)^2 / (n:ℝ)) * D^2 +
      4 * (signal W n f σ - signal V n f σ)^2 +
      ((12*(2*B)^2*(supBound f)^2)^2 / (n:ℝ)^5) * ∑ i, (gap W V n σ i)^2) := by
  have hn := c.width
  have hb : |α * factor W n - α * factor V n| ≤ 2*B / (n:ℝ)^2 * D := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul ha (c.change h hd) (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have hv : |α * factor V n| ≤ 2*B / (n:ℝ)^2 := by
    rw [abs_mul]
    exact (mul_le_mul ha (c.bound V) (abs_nonneg _) zero_le_two).trans_eq (by ring)
  have he := output_square (laws W n σ) (laws V n σ) P.menu.mark P.menu.unit
    (weights n f) (fun i => weight_le n f i.val) (α*factor W n) (α*factor V n)
  rw [card_index] at he
  refine he.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) zero_le_two)
  · rw [← sq_abs (α * factor W n - _)]
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      (by positivity : 0 ≤ (n:ℝ)^3 * (2*supBound f)^2)).trans_eq
    field_simp
  · rw [mul_assoc α,mul_assoc α,← mul_sub,mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs,show (2:ℝ)^2 = 4 by norm_num] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← sq_abs (α * factor V n)]
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) hv 2) (by norm_num : (0:ℝ) ≤ 12)) (sq_nonneg (supBound f))
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 2)
    (by positivity : 0 ≤ (n:ℝ)^3)).trans_eq
  field_simp

theorem FactorControl.integrated (c : FactorControl P n B) (f : RealTest)
    (h : Close W V D) (hd : 0 < D) (ha : |α| ≤ 2) :
    (∫ σ, (transformed W n f α σ - transformed V n f α σ)^2 ∂ν.val.toMeasure) ≤
      2 * (noiseCost B (supBound f) n * D^2 +
        4 * (∫ σ, (signal W n f σ - signal V n f σ)^2 ∂ν.val.toMeasure)) := by
  let A := ((2*B)^2 * (2*supBound f)^2 / (n:ℝ)) * D^2
  let M := (12*(2*B)^2*(supBound f)^2)^2 / (n:ℝ)^5
  have hs : Integrable (fun σ => 4 * (signal W n f σ - signal V n f σ)^2)
      ν.val.toMeasure := (((signal_local W n f).memLp_two ν.val).sub
      ((signal_local V n f).memLp_two ν.val)).integrable_sq.const_mul _
  have hg : Integrable (fun σ => M * ∑ i, gap W V n σ i ^ 2) ν.val.toMeasure :=
    (integrable_finsetSum _ (fun i _ => (gap_local W V n i).square.integrable ν.val)).const_mul _
  have hc : Integrable (fun _ => A) ν.val.toMeasure := integrable_const _
  apply (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    (((hc.add hs).add hg).const_mul 2) (.of_forall (c.pointwise f h hd ha))).trans
  rw [integral_const_mul,integral_add' (hc.add hs) hg, integral_add' hc hs,
    integral_const,probReal_univ,one_smul, integral_const_mul, integral_const_mul]
  have hn := c.width
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.total_square n)
    (by unfold M; positivity : 0 ≤ M))).trans_eq
  unfold A M noiseCost
  field_simp
  ring

theorem eventually_transform (P : Protocol ν p) (f : RealTest) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {W V : Allowed P s} {D α : ℝ},
      Close W V D → 0 < D → |α| ≤ 2 →
      (∫ σ, (transformed W n f α σ - transformed V n f α σ)^2 ∂ν.val.toMeasure) ≤ ε * D^2 := by
  obtain ⟨C,hC,h⟩ := eventually_factor P
  filter_upwards [h,(noiseCost_limit C (supBound f)).eventually_le_const
    (show 0 < ε/4 by positivity),eventually_signal P f (show 0 < ε/16 by positivity)]
    with n hc hn hs
  intro s W V D α hD hd ha
  apply (hc.integrated f hD hd ha).trans
  linarith only [hs hD hd,mul_le_mul_of_nonneg_right hn (sq_nonneg D)]

end UniqueCFT.Report.Restart
end
