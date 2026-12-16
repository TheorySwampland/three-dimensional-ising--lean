module

public import UniqueCFT.Lattice.Report.Restart.Output
public import UniqueCFT.Lattice.Report.Renewal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Choose an admissible relative interval and a response constant
before the calibration probe. The actual transition exists for every
point of the interval and its letters satisfy the uniform comparison. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter Set
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n N : ℕ} {i : P.menu.I} {B L α m d r : ℝ} {W : Allowed P s}

theorem reference_half (P : Protocol ν p) :
    ∀ᶠ n : ℕ in atTop, ∀ i, ∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
      W.error n i (W.referenceGain n) ≤ P.menu.slack / 2 := by
  obtain ⟨θ,hθ,h⟩ := P.error_bound
  apply eventually_all.mpr
  intro i
  obtain ⟨C,_,hC⟩ := h i
  have h₀ : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hh := h₀.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hC,P.eventually_fit,P.eventually_positive,hh.eventually_le_const
    (half_pos P.menu.room)] with n he hf hp hs s W hi
  have hg := hp s W
  have ha := he s W hi (hf i) _ hg (by linarith only [hg])
  rw [div_self hg.ne',sub_self,abs_zero,add_zero] at ha
  exact ha.trans hs

theorem OutputSlope.error (h : OutputSlope P n L)
    (hi : P.applicable (s*n) i) (hf : (P.menu.rule i).Fits n) (ha : α ∈ Icc (1/2:ℝ) 2) :
    W.error n i (α*W.referenceGain n) ≤ W.error n i (W.referenceGain n) +
      Fintype.card P.menu.A * (L*|α-1|) := by
  rw [W.error_sum hi hf,W.error_sum hi hf]
  have hc : (Fintype.card P.menu.A:ℝ) * (L*|α-1|) =
      ∑ _b : P.menu.A, L*|α-1| := by simp [nsmul_eq_mul]
  rw [hc,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum ?_
  intro b _
  let A := fun (t : ℝ) (σ : SpinConfiguration) => (W.output n i t σ).mass b
  let T := fun σ => ((P.menu.rule i).sensor.read
    (normalizedMagnetization ν p ((s*n:ℕ):ℝ)⁻¹ σ)).mass b
  have h₁ : SpinLocal (P.domain (s*n) i) (fun σ => |A (W.referenceGain n) σ - T σ|) := by
    intro σ τ he
    simp only [A,T,W.output_local hf _ σ τ he,hi.2.2.1.1 σ τ he]
  have h₂ : SpinLocal (P.domain (s*n) i) (fun σ =>
      |A (α*W.referenceGain n) σ - A (W.referenceGain n) σ|) := by
    intro σ τ he
    simp only [A,W.output_local hf _ σ τ he]
  have he := h s W i b α ha 1 (by norm_num)
  rw [one_mul] at he
  refine le_trans ?_ (add_le_add le_rfl he)
  rw [← integral_add (h₁.integrable _) (h₂.integrable _)]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((h₁.integrable _).add (h₂.integrable _)) (.of_forall fun σ =>
      (abs_sub_le _ (A (W.referenceGain n) σ) _).trans_eq (add_comm _ _))

theorem small_interval (hr : r ≤ 1/2) (ha : |α-1| ≤ r) : α ∈ Icc (1/2:ℝ) 2 := by
  have ht := abs_le.mp ha
  constructor <;> linarith only [ht.1,ht.2,hr]

theorem interval_gap (ha : α ∈ Icc (1-r) (1+r)) : |α-1| ≤ r := by
  rw [abs_le]
  constructor <;> linarith only [ha.1,ha.2]

theorem OutputSlope.ready (h : OutputSlope P n L) (hL : 0 < L) (hm : 0 < m)
    (hf : m ≤ P.menu.floor) (hd : d ≤ P.menu.slack) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hl : r ≤ m*d/(2*L)) {δ : ℝ} (H : P.Ready n δ)
    (he : ∀ i, ∀ s, ∀ W : Allowed P s, P.applicable (s*n) i →
      W.error n i (W.referenceGain n) ≤ P.menu.slack / 2) : P.Ready n r := by
  refine ⟨H.width,hr,H.fits,H.available,H.positive,?_⟩
  intro s W i hi t ht
  have hp := H.positive s W
  let α := t / W.referenceGain n
  have ha : |α-1| ≤ r := ht
  have hu := h.error (W := W) hi (H.fits i) (small_interval hr' ha)
  rw [show α * W.referenceGain n = t from div_mul_cancel₀ _ hp.ne'] at hu
  have hc : (Fintype.card P.menu.A:ℝ)*m ≤ 1 := by
    let Q := (P.menu.rule i).law 0
    have hq : ∀ b, m ≤ Q.mass b := fun b => hf.trans ((P.menu.rule i).lower _ _)
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Q.total] using
      (Finset.sum_le_sum (s := Finset.univ) (fun b _ => hq b))
  have hx : L*|α-1| ≤ m*(P.menu.slack/2) := by
    have hy := (le_div_iff₀ (by positivity : 0 < 2*L)).mp hl
    linarith only [hy,mul_le_mul_of_nonneg_left ha hL.le,mul_le_mul_of_nonneg_left hd hm.le]
  have hb := mul_le_mul_of_nonneg_right hc (half_pos P.menu.room).le
  rw [one_mul,mul_assoc] at hb
  exact hu.trans ((add_le_add (he i s W hi)
    ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans hb)).trans_eq (add_halves _))

theorem uniform_admit (ν : CriticalState) (p : NormalizationTest) (hB : 0 < B)
    (hd : 0 < d) (hm : 0 < m) (g : Fin N → RealTest)
    (hg : ∀ j, HasCompactSupport ⇑(g j) ∧ tsupport ⇑(g j) ⊆ Metric.ball 0 (1/2)) :
    ∃ r L : ℝ, 0 < r ∧ r ≤ 1/2 ∧ 0 < L ∧ ∀ P : Protocol ν p,
      m ≤ P.menu.floor → d ≤ P.menu.slack → Slope P B g →
      ∀ᶠ n : ℕ in atTop, ∃ H : P.Ready n r, ∀ s, ∀ W : Allowed P s, ∀ i,
        P.applicable (s*n) i → ∀ θ ∈ Icc (1-r) (1+r), ∃ Y : Allowed P (s*n),
          W.Follows Y H.width (θ*W.referenceGain n) ∧ Y.slot = i ∧
          ∀ θ' ∈ Icc (1-r) (1+r), ∀ Z : Allowed P (s*n),
            W.Follows Z H.width (θ'*W.referenceGain n) → Z.slot = i →
              LetterClose Y Z (L*|θ-θ'|) := by
  obtain ⟨L,hL,h⟩ := uniform_output ν p hB g hg
  let r := min (1/2) (m*d/(2*L))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := min_le_left _ _
  refine ⟨r,L,hr,hr',hL,?_⟩
  intro P hf hs hu
  obtain ⟨_,_,hh⟩ := P.eventually_ready
  filter_upwards [h P hu,hh,reference_half P] with n hl H he
  have H' := hl.ready hL hm hf hs hr hr' (min_le_right _ _) H he
  refine ⟨H',?_⟩
  intro s W i hi θ hθ
  have hα := interval_gap hθ
  have ha : W.error n i (θ*W.referenceGain n) ≤ P.menu.slack := by
    refine H'.accepts s W i hi _ ?_
    rw [mul_div_cancel_right₀ _ (H'.positive s W).ne']
    exact hα
  have hy := W.advance_follows H'.width hi (H'.fits i) ha
  refine ⟨_,hy,rfl,?_⟩
  intro θ' hθ' Z hz hi'
  exact hl.letter (small_interval hr' hα) (small_interval hr' (interval_gap hθ')) hy hz hi'.symm

end UniqueCFT.Report.Restart
end
