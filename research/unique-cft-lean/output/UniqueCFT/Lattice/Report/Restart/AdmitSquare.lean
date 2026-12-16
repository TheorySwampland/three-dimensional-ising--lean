module

public import UniqueCFT.Lattice.Report.Restart.SlopeSquare
public import UniqueCFT.Lattice.Report.Restart.Admit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Leave half of the admissibility budget unused. This permits
perturbations of the underlying instruments. The slope controls the
second moment of the response of every output letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory QFTModel.Ising3D Filter Set
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n N : ℕ} {B L K m d r : ℝ}

structure Admissible (P : Protocol ν p) (n : ℕ) (r L : ℝ) : Prop where
  slope : LetterSlope P n L
  margin : ∀ s, ∀ W : Allowed P s, ∀ i, P.applicable (s*n) i →
    ∀ t, |t / W.referenceGain n - 1| ≤ r → W.error n i t ≤ P.menu.slack / 2

private theorem reference_quarter (P : Protocol ν p) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
      W.error n i (W.referenceGain n) ≤ P.menu.slack / 4 := by
  obtain ⟨θ,hθ,h⟩ := P.error_bound
  apply eventually_all.mpr
  intro i
  obtain ⟨C,_,hC⟩ := h i
  have h₀ : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hh := h₀.const_mul C
  rw [mul_zero] at hh
  have hs : 0 < P.menu.slack / 4 := div_pos P.menu.room (by norm_num)
  filter_upwards [hC,P.eventually_fit,P.eventually_positive,hh.eventually_le_const hs]
    with n he hf hp ht s W hi
  have hg := hp s W
  have ha := he s W hi (hf i) _ hg (by linarith only [hg])
  rw [div_self hg.ne',sub_self,abs_zero,add_zero] at ha
  exact ha.trans ht

theorem OutputSlope.admissible (h : OutputSlope P n K) (hK : 0 < K)
    (hs : LetterSlope P n L) (hm : 0 < m) (hf : m ≤ P.menu.floor)
    (hd : d ≤ P.menu.slack) (hr : r ≤ 1/2) (hl : r ≤ m*d/(4*K))
    {δ : ℝ} (H : P.Ready n δ)
    (he : ∀ i, ∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
      W.error n i (W.referenceGain n) ≤ P.menu.slack / 4) : Admissible P n r L := by
  refine ⟨hs,?_⟩
  intro s W i hi t ht
  have hp := H.positive s W
  let α := t / W.referenceGain n
  have ha : |α-1| ≤ r := ht
  have hu := h.error (W := W) hi (H.fits i) (small_interval hr ha)
  rw [show α * W.referenceGain n = t from div_mul_cancel₀ _ hp.ne'] at hu
  have hc : (Fintype.card P.menu.A:ℝ)*m ≤ 1 := by
    let Q := (P.menu.rule i).law 0
    have hq : ∀ b, m ≤ Q.mass b := fun b => hf.trans ((P.menu.rule i).lower _ _)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Q.total] using
      (Finset.sum_le_sum (s := Finset.univ) (fun b _ => hq b))
  have hx : K*|α-1| ≤ m*(P.menu.slack/4) := by
    have hy := (le_div_iff₀ (by positivity : 0 < 4*K)).mp hl
    linarith only [hy,mul_le_mul_of_nonneg_left ha hK.le,mul_le_mul_of_nonneg_left hd hm.le]
  have hb := mul_le_mul_of_nonneg_right hc (div_nonneg P.menu.room.le (by norm_num : 0 ≤ (4:ℝ)))
  rw [one_mul,mul_assoc] at hb
  exact hu.trans ((add_le_add (he i s W hi)
    ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hb)).trans_eq (by ring))

theorem uniform_admit_square (ν : CriticalState) (p : NormalizationTest) (hB : 0 < B)
    (hd : 0 < d) (hm : 0 < m) (g : Fin N → RealTest)
    (hg : ∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < L ∧ ∀ P : Protocol ν p,
      m ≤ P.menu.floor → d ≤ P.menu.slack → Slope P B g →
      ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, Admissible P n r L ∧
        ∀ s, ∀ W : Allowed P s, ∀ i, P.applicable (s*n) i →
        ∀ θ ∈ Icc (1-r) (1+r), ∃ Y : Allowed P (s*n),
          W.Follows Y H.width (θ*W.referenceGain n) ∧ Y.slot = i ∧
          ∀ θ' ∈ Icc (1-r) (1+r), ∀ Z : Allowed P (s*n),
            W.Follows Z H.width (θ'*W.referenceGain n) → Z.slot = i →
              LetterClose Y Z (L*|θ-θ'|) := by
  obtain ⟨K,hK,h⟩ := uniform_output ν p hB g hg
  obtain ⟨L,hL,h'⟩ := uniform_letter_slope ν p hB g hg
  let r := min (1/2) (m*d/(4*K))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := min_le_left _ _
  refine ⟨r,L,hr,hr',hL,?_⟩
  intro P hf hs hu
  obtain ⟨_,_,hh⟩ := P.eventually_ready
  filter_upwards [h P hu,h' P hu,hh,reference_quarter P] with n ho hl H he
  have hA := ho.admissible hK hl hm hf hs hr' (min_le_right _ _) H he
  have H' : P.Ready n r := ⟨H.width,hr,H.fits,H.available,H.positive,
    fun s W i hi t ht => (hA.margin s W i hi t ht).trans (half_le_self P.menu.room.le)⟩
  refine ⟨H',hA,?_⟩
  intro s W i hi θ hθ
  have hα := interval_gap hθ
  have ha : W.error n i (θ*W.referenceGain n) ≤ P.menu.slack := by
    refine H'.accepts s W i hi _ ?_
    rw [mul_div_cancel_right₀ _ (H'.positive s W).ne']
    exact hα
  have hy := W.advance_follows H'.width hi (H'.fits i) ha
  refine ⟨_,hy,rfl,?_⟩
  intro θ' hθ' Z hz hi' z b
  have ht := hl hy hz hi'.symm (small_interval hr' hα)
    (small_interval hr' (interval_gap hθ')) z b
  exact Observation.integral_abs_le_of_sq ((delta_local _ _ z b).memLp_two ν.val)
    (mul_nonneg hL.le (abs_nonneg _)) ht

end UniqueCFT.Report.Restart
end
