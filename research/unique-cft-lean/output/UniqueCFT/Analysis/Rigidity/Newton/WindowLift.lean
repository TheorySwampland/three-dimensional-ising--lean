module

public import UniqueCFT.Analysis.Rigidity.Newton.LiftTracks
public import UniqueCFT.Analysis.Rigidity.Newton.WindowEstimate
import UniqueCFT.Analysis.Rigidity.Newton.CoverMargin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Lift angular estimates at the ramified radius. Inside the narrow
window the angle distortion is multiplied by the ratio of scales.
The leading powers cancel this ratio exactly. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Window

open Filter Set Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : (E × ℝ) × ℝ → ℝ} {a : E} {p q k : ℕ} {M ρ : ℝ}

private theorem increase {C D X Y K : ℝ} (h : Y ≤ C*K^k*|X|)
    (hK : 1 ≤ K) (hc : C ≤ D) : Y ≤ D*K^k*|X| :=
  h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hK) _)) (abs_nonneg _))

set_option maxHeartbeats 700000 in
theorem lifted (W : Window f g a p q k M ρ) (P : Pattern g a (-M) M k) :
    ∃ D ≥ (1:ℝ), ∃ ε > (0:ℝ),
    ∀ y ∈ ball a ε, ∀ t ∈ Ioc (0:ℝ) ε, ∀ u : ℝ, |u| ≤ ρ →
    (∃ b ∈ expanded p q P.B, |u-b (y,t^p)|^k ≤ D*|f ((y,t^p),u)|) ∧
    ∀ z ∈ ball a ε, ∀ s ∈ Ioc (0:ℝ) t, ∀ w : ℝ, |w| ≤ ρ →
    ∀ K ≥ (1:ℝ), Follows (expanded p q P.B) K y (t^p) u z (s^p) w →
      |f ((z,s^p),w)| ≤ D*K^k*|f ((y,t^p),u)| := by
  obtain ⟨A,ha,d,hd,hw⟩ := W.bounds
  obtain ⟨C,hc,e,he,hp⟩ := P.estimates
  obtain ⟨η,hη,i,hi,hm⟩ := P.margin
  let D := max A (max C (max (A*A) (A*(M/η)^k*C)))
  have hA : A ≤ D := le_max_left _ _
  have hC : C ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hAA : A*A ≤ D := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hM : A*(M/η)^k*C ≤ D := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  let ε := min d (min e i)
  have hε : 0 < ε := lt_min hd (lt_min he hi)
  have hd' : ε ≤ d := min_le_left _ _
  have he' : ε ≤ e := (min_le_right _ _).trans (min_le_left _ _)
  have hi' : ε ≤ i := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨D,ha.trans hA,ε,hε,?_⟩
  intro y hy t ht u hu
  obtain ⟨_,hx,hX⟩ := hw y (ball_subset_ball hd' hy) t ⟨ht.1,ht.2.trans hd'⟩ u hu
  have hr := pow_pos ht.1 q
  rcases le_total (M*t^q) |u| with hout | hin
  · have hb : (fun _ => (0:ℝ)) ∈ expanded p q P.B := Finset.mem_insert_self _ _
    refine ⟨⟨_,hb,?_⟩,?_⟩
    · rw [sub_zero]
      exact (hx hout).trans (mul_le_mul_of_nonneg_right hA (abs_nonneg _))
    intro z hz s hs w hρ K hK hf
    have h₁ := hf _ hb
    rw [sub_zero,sub_zero] at h₁
    have hy' := (hw z (ball_subset_ball hd' hz) s
      ⟨hs.1,hs.2.trans (ht.2.trans hd')⟩ w hρ).1
    have hdq := pow_le_pow_left₀ hs.1.le hs.2 q
    exact increase (outer_compare hK W.large (pow_pos hs.1 q) hdq
      (zero_le_one.trans ha) hout (hx hout) hy' h₁) hK hAA
  obtain ⟨⟨b,hb,hgap⟩,hcmp⟩ := hp y (ball_subset_ball he' hy) t ⟨ht.1,ht.2.trans he'⟩
    (u/t^q) (angle_mem hr hin)
  have hb' : raised p q b ∈ expanded p q P.B := raised_mem hb
  have hx' : |u-t^q*b (y,t)|^k ≤ C*|f ((y,t^p),u)| := by
    rw [gap hr, mul_pow, hX]
    exact (mul_le_mul_of_nonneg_left hgap (pow_nonneg hr.le _)).trans_eq (by ring)
  refine ⟨⟨_,hb',?_⟩,?_⟩
  · rw [raised_eval W.p_pos _ _ _ ht.1.le]
    exact hx'.trans (mul_le_mul_of_nonneg_right hC (abs_nonneg _))
  intro z hz s hs w hρ K hK hf
  obtain ⟨hy',_,hY⟩ := hw z (ball_subset_ball hd' hz) s
    ⟨hs.1,hs.2.trans (ht.2.trans hd')⟩ w hρ
  have hdq := pow_le_pow_left₀ hs.1.le hs.2 q
  have hs' := pow_pos hs.1 q
  have h₁ (c : Track E) (hc : c ∈ P.B) : |w-s^q*c (z,s)| ≤ K*|u-t^q*c (y,t)| := by
    have hh := hf _ (raised_mem hc)
    rw [raised_eval W.p_pos _ _ _ hs.1.le,raised_eval W.p_pos _ _ _ ht.1.le] at hh
    exact hh
  rcases le_total (M*s^q) |w| with hout | hin'
  · obtain ⟨hl,hu'⟩ := hm z (ball_subset_ball hi' hz) s
      ⟨hs.1,hs.2.trans (ht.2.trans hi')⟩ b hb
    have hb'' : |b (z,s)| ≤ M-η := abs_le.mpr ⟨by linarith only [hl],hu'.le⟩
    have hK' := zero_le_one.trans hK
    have hw' := pow_le_pow_left₀ (abs_nonneg _) (h₁ b hb) k
    rw [mul_pow] at hw'
    exact increase (outside_compare W.large hs' hη (zero_le_one.trans ha) hout hb'' hy'
      (hw'.trans (mul_le_mul_of_nonneg_left hx' (pow_nonneg hK' _)))) hK hM
  have hK' : 1 ≤ K*t^q/s^q := (one_le_div hs').mpr
    (hdq.trans (le_mul_of_one_le_left hr.le hK))
  have hh := hcmp z (ball_subset_ball he' hz) s hs (w/s^q) (angle_mem hs' hin')
    _ hK' (fun c hc => angle_compare hs' hdq (h₁ c hc))
  apply increase _ hK hC
  rw [hY,hX]
  exact (mul_le_mul_of_nonneg_left hh (pow_nonneg hs'.le k)).trans_eq (shrink hs' k _ _ _ _)

end UniqueCFT.Rigidity.Newton.Window
end
