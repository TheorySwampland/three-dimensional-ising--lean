module

public import UniqueCFT.Model.Report.Gauge.Change
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A monotone calibration signal survives every surrounding record.
A small core controls the central secant and a summable mixed record
comparison controls the change of the record itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

open Probe Restart Radial
open Instrument (likelihood)

variable {f : RealTest} {M : EvenMarker P f} {W V : Allowed P s} {A B : Allowed P (s*n)}
    {hn : 0 < n} {w : Weight} {a : P.menu.A} {u : P.menu.I} {α β : ℝ}

variable {L c : ℝ}

theorem sample_center (M : EvenMarker P f) (w : Weight) (a : P.menu.A) (j : ℕ)
    (h : Small ν (s*n) ρ ε) (he : 0 ≤ ε)
    (hy : W.Follows A hn (α * W.referenceGain n)) (hi : A.slot = u)
    (hf : SpinLocal (inner (s*n) 0 ρ) (central M A)) :
    |sample M w u a hn j W α - response W n f α| ≤ ε := by
  rw [← integral_central M hy]
  apply le_of_tendsto (((observed_limit M w a j hy hi).sub tendsto_const_nhds).abs)
  exact .of_forall fun k => h.bound he hf (record_test W A j k (fun _ => a) (fun _ => a))
    (outside_test W.pos hn j k) (central_abs M A)

theorem integral_bound (ν : CriticalState) (hf : SpinLocal T F) (hu : ∀ σ, |F σ| ≤ C) :
    (∫ σ, |F σ| ∂ν.val.toMeasure) ≤ C := by
  simpa using integral_mono (hf.integrable ν.val).abs (integrable_const C) hu

theorem central_secant (M : EvenMarker P f)
    (h : Small ν (s*n) ρ ε) (he : 0 ≤ ε)
    (hy : W.Follows A hn (α * W.referenceGain n))
    (hz : W.Follows B hn (β * W.referenceGain n))
    (ha : α ∈ Set.Icc (1/2:ℝ) 2) (hb : β ∈ Set.Icc (1/2:ℝ) 2)
    (hf : SpinLocal (inner (s*n) 0 ρ) (central M A))
    (hg : SpinLocal (inner (s*n) 0 ρ) (central M B))
    (hx : Positive T X) (hd : Disjoint T (cell (s*n) 0)) :
    |weightedMean ν X (central M B) - weightedMean ν X (central M A) -
      (response W n f β - response W n f α)| ≤ (4 * ε) * |β-α| ∧
    |response W n f β - response W n f α| ≤ 4 * |β-α| := by
  have hs : SpinLocal (inner (s*n) 0 ρ) (fun σ => central M B σ - central M A σ) :=
    fun σ τ e => congrArg₂ (· - ·) (hg σ τ e) (hf σ τ e)
  have hh := integral_bound ν hs (central_diff M hz hy hb ha)
  rw [← integral_central M hy,← integral_central M hz,
    ← integral_sub (hg.integrable ν.val) (hf.integrable ν.val),← mean_sub ν hx.support hg hf]
  exact ⟨(h hs hx hd).trans ((mul_le_mul_of_nonneg_left hh he).trans_eq (by ring)),
    (abs_integral_le_integral_abs).trans hh⟩

def drift (C m L ε : ℝ) := expense C m * charge 1 (3*(ε+ε)) * L + 4*ε

theorem drift_tiny (C m L : ℝ) (hc : 0 < c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), drift C m L ε ≤ c := by
  have he : Tendsto (fun ε : ℝ => 3*(ε+ε)) (𝓝[>] 0) (𝓝[≥] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [zero_add,mul_zero,id_eq] using
        ((tendsto_id (α := ℝ) (x := 𝓝 0)).add tendsto_id).const_mul (3:ℝ)
          |>.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε he'
      have hh : 0 < ε := he'
      exact show 0 ≤ 3*(ε+ε) by positivity
  have ht := (((charge_limit (by decide : 0 < 1)).comp he).const_mul (expense C m)).mul_const L
  have hh := ht.add ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
    (s := Set.Ioi 0))).const_mul (4:ℝ))
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hh
  exact hh.eventually_le_const hc

private theorem ordered {x y a b : ℝ} (hd : 0 ≤ δ)
    (hu : 2*c*δ ≤ x) (hb : |x| ≤ 4*δ) (hm : |y-a| ≤ b*δ)
    (ht : |a-x| ≤ t*δ) (hv : b+t ≤ c) : c*δ ≤ y ∧ y ≤ (4+c)*δ := by
  have hw : |y-x| ≤ c*δ :=
    (abs_sub_le _ _ _).trans ((add_le_add hm ht).trans
      ((add_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hv hd)))
  constructor <;> linarith only [hu,(abs_le.mp hw).1,(abs_le.mp hw).2,(abs_le.mp hb).2]

set_option maxHeartbeats 600000 in
theorem sample_slope (M : EvenMarker P f) (w : Weight) (a : P.menu.A) (j : ℕ)
    (h : Forecast ν (s*n) r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hs : Small ν (s*n) ρ ε) (he : 0 ≤ ε) (hL : 0 ≤ L)
    (hy : W.Follows A hn (α * W.referenceGain n)) (hi : A.slot = u)
    (hz : W.Follows B hn (β * W.referenceGain n)) (hi' : B.slot = u)
    (ha : α ∈ Set.Icc (1/2:ℝ) 2) (hb : β ∈ Set.Icc (1/2:ℝ) 2) (hab : α ≤ β)
    (hf : SpinLocal (inner (s*n) 0 ρ) (central M A))
    (hg : SpinLocal (inner (s*n) 0 ρ) (central M B))
    (hl : LetterClose A B (L * |α - β|))
    (hd : drift C m L ε ≤ c)
    (hu : 2*c*(β-α) ≤ response W n f β - response W n f α) :
    c*(β-α) ≤ sample M w u a hn j W β - sample M w u a hn j W α ∧
      sample M w u a hn j W β - sample M w u a hn j W α ≤ (4+c)*(β-α) := by
  let x := fun _ : Site => a
  have ht := (observed_limit M w a j hz hi').sub (observed_limit M w a j hy hi)
  have hp (k : ℕ) : c*(β-α) ≤ observed M a j W B k - observed M a j W A k ∧
      observed M a j W B k - observed M a j W A k ≤ (4+c)*(β-α) := by
    have h₁ := central_secant M hs he hy hz ha hb hf hg
      (record_test W A j k x x) (outside_test W.pos hn j k)
    have h₂ := coarse_small h hr hc hm hm' hs he
      (record_positive (fun _ => W) x (layer n j k)) (layer_away W.pos hn j k)
      (central_positive M B).support (central_abs M B) hg (mul_nonneg hL (abs_nonneg _)) hl x
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h₁
    rw [abs_sub_comm,abs_sub_comm α β,abs_of_nonneg (sub_nonneg.mpr hab),← mul_assoc] at h₂
    refine ordered (sub_nonneg.mpr hab) hu h₁.2 ?_ h₁.1 hd
    unfold observed test x
    rw [sub_sub_sub_cancel_right]
    exact h₂
  exact ⟨ge_of_tendsto ht (.of_forall fun k => (hp k).1),
    le_of_tendsto ht (.of_forall fun k => (hp k).2)⟩

end UniqueCFT.Report.Gauge
end
