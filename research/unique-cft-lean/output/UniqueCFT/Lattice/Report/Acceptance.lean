module

public import UniqueCFT.Lattice.Report.Push
public import UniqueCFT.Lattice.Report.Response.Block.Allowed
import Mathlib.Tactic.Linarith

/-! Uniform acceptance of all sufficiently accurate gains. The ratio
threshold is selected once for the entire finite menu and every earlier
allowed instrument. The choice of the next slot stays independent of the
preceding letter table. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter MeasureTheory QFTModel.Ising3D Mixing
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {i : P.menu.I} {t δ θ : ℝ}

theorem Allowed.error_sum (W : Allowed P s)
    (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n) (t : ℝ) :
    W.error n i t = ∑ b, ∫ σ, |(W.output n i t σ).mass b -
      ((P.menu.rule i).sensor.read (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).mass b|
      ∂ν.val.toMeasure := by
  let f := fun b σ => |(W.output n i t σ).mass b -
    ((P.menu.rule i).sensor.read (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).mass b|
  have hl (b : P.menu.A) : SpinLocal (P.domain (s*n) i) (f b) := by
    intro σ τ he
    unfold f
    rw [W.output_local hf t σ τ he, hi.2.2.1.1 σ τ he]
  rw [← integral_finsetSum Finset.univ (fun b _ => (hl b).integrable ν.val)]
  apply integral_congr_ae
  exact ae_of_all _ fun σ => Finset.sum_congr rfl fun b _ => abs_sub_comm _ _

namespace Protocol

variable (P)

/-- One block ratio and one relative tolerance work for all future
steps. Every applicable target slot may be used. -/
structure Ready (P : Protocol ν p) (n : ℕ) (δ : ℝ) : Prop where
  width : 0 < n
  tolerance : 0 < δ
  fits : ∀ i, (P.menu.rule i).Fits n
  available : ∀ s : ℕ, 0 < s → ∃ i, P.applicable (s*n) i
  positive : ∀ s : ℕ, ∀ W : Allowed P s, 0 < W.referenceGain n
  accepts : ∀ s : ℕ, ∀ W : Allowed P s, ∀ i, P.applicable (s*n) i →
    ∀ t, |t / W.referenceGain n - 1| ≤ δ → W.error n i t ≤ P.menu.slack

theorem eventually_positive : ∀ᶠ n in atTop, ∀ s, ∀ W : Allowed P s, 0 < W.referenceGain n := by
  obtain ⟨_, _, h⟩ := P.window_square
  have h0 : tsupport ⇑(0 : RealTest) ⊆ Metric.closedBall 0 0 := by simp
  obtain ⟨_, _, he⟩ := h 0 (by norm_num) 0 h0
  exact he.mono fun _ hn s W => (hn s W).1

theorem eventually_available :
    ∀ᶠ n in atTop, ∀ s : ℕ, 0 < s → ∃ i, P.applicable (s*n) i := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp P.late
  exact (eventually_ge_atTop b).mono fun _ hn _ hs => hb _ (hn.trans (Nat.le_mul_of_pos_left _ hs))

theorem eventually_ready_of_bound (hθ : 0 < θ)
    (h : ∀ i : P.menu.I, ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ s, ∀ W : Allowed P s,
      P.applicable (s*n) i → (P.menu.rule i).Fits n → ∀ t, 0 < t → t ≤ 2 * W.referenceGain n →
      W.error n i t ≤ C * ((n:ℝ)^(-θ) + |t / W.referenceGain n - 1|)) :
    ∃ δ > 0, ∀ᶠ n in atTop, P.Ready n δ := by
  choose C hc hC using h
  let M := 1 + ∑ i, C i
  have hm : 0 < M := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun i _ => (hc i).le)
  have hbound (i : P.menu.I) : C i ≤ M :=
    (Finset.single_le_sum (f := C) (fun j _ => (hc j).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  let d := min (1/2) (P.menu.slack / (2*M))
  have hd : 0 < d := by have := P.menu.room; unfold d; positivity
  have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, P.eventually_fit, P.eventually_available,
    P.eventually_positive, eventually_all.mpr hC, hh.eventually_le_const hd]
    with n hn hf ha hp he hsmall
  refine ⟨hn, hd, hf, ha, hp, ?_⟩
  intro s W i hi t ht
  have hg := hp s W
  have hx := abs_le.mp (ht.trans (min_le_left _ _))
  have ht' : 0 < t := by
    have ha : 0 < t / W.referenceGain n := by linarith only [hx.1]
    simpa only [zero_mul] using (lt_div_iff₀ hg).mp ha
  have ht'' : t ≤ 2 * W.referenceGain n := (div_le_iff₀ hg).mp (by linarith only [hx.2])
  apply (he i s W hi (hf i) t ht' ht'').trans
  have hd' := (le_div_iff₀ (show 0 < 2*M by positivity)).mp
    (show d ≤ P.menu.slack / (2*M) from min_le_right _ _)
  exact (mul_le_mul (hbound i) (add_le_add hsmall ht)
    (add_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (abs_nonneg _)) hm.le).trans
    (by linarith only [hd'])

end Protocol
end UniqueCFT.Report
end
