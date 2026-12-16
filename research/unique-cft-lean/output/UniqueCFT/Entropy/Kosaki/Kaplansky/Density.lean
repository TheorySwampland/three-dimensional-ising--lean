module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Fixed
public import UniqueCFT.Entropy.Kosaki.Kaplansky.Resolve
public import UniqueCFT.Entropy.Kosaki.Kaplansky.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Real Kaplansky density on a finite family of vectors.
Both an operator and its adjoint are approximated by a single element
of a possibly nonclosed star algebra. Any strict operator norm budget
above the target norm suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : StarSubalgebra ℝ (H →L[ℝ] H)} {x z : H →L[ℝ] H} {K ε : ℝ}

theorem of_step {a : H →L[ℝ] H} (h : step x a = a) : x = (2 : ℝ) • clip a := by
  have he := congrArg (· * base a) h
  rw [step, smul_mul_assoc, mul_assoc, gram_base, mul_one] at he
  rw [clip, ← he, smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]

theorem exists_preimage (hx : x ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer)
    (hk : ‖x‖ < K) :
    ∃ a ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer, x = (K * 2) • clip a := by
  have hp := (norm_nonneg x).trans_lt hk
  have hy : K⁻¹ • x ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer := by
    rw [← bicommutant_set] at hx ⊢
    exact (bicommutant S).smul_mem hx _
  have hn : ‖K⁻¹ • x‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_lt_iff₀ hp, mul_one]
    exact hk
  obtain ⟨a, ha, he⟩ := fixed_in_bicommutant hy hn
  refine ⟨a, ha, ?_⟩
  rw [mul_smul, ← of_step he, smul_inv_smul₀ hp.ne']

theorem norm_approximation (hz : z ∈ S.topologicalClosure)
    (hk : ‖z‖ < K) {w : Finset H} (hw : ∀ v ∈ w, Near x z v ε) :
    ∃ y ∈ S, ‖y‖ < K ∧ ∀ v ∈ w, Near x y v ε := by
  have he : ∀ᶠ y in 𝓝 z, ∀ v ∈ w, Near x y v ε := by
    rw [eventually_all_finset]
    intro v hv
    have hc : Continuous (fun y : H →L[ℝ] H => dist (x v) (y v)) :=
      continuous_const.dist (ContinuousLinearMap.apply ℝ H v).continuous
    have hs : Continuous (fun y : H →L[ℝ] H => dist (star x v) (star y v)) :=
      continuous_const.dist ((ContinuousLinearMap.apply ℝ H v).continuous.comp
        ContinuousLinearMap.adjoint.continuous)
    exact (hc.continuousAt.eventually (gt_mem_nhds (hw v hv).1)).and
      (hs.continuousAt.eventually (gt_mem_nhds (hw v hv).2))
  have hh : ∀ᶠ y in 𝓝 z, ‖y‖ < K := continuous_norm.continuousAt.eventually (gt_mem_nhds hk)
  have hu : z ∈ closure (S : Set (H →L[ℝ] H)) := hz
  obtain ⟨y, hy, hm⟩ := mem_closure_iff_nhds.mp hu _ (hh.and he)
  exact ⟨y, hm, hy⟩

theorem exists_bounded (hx : x ∈ (S : Set (H →L[ℝ] H)).centralizer.centralizer)
    (hk : ‖x‖ < K) (w : Finset H) (hε : 0 < ε) :
    ∃ y ∈ S, ‖y‖ < K ∧ ∀ v ∈ w, Near x y v ε := by
  obtain ⟨r, hr, hl⟩ := exists_between hk
  have hp := (norm_nonneg x).trans_lt hr
  have h2 : 0 < r * 2 := by positivity
  obtain ⟨a, ha, he⟩ := exists_preimage hx hr
  obtain ⟨b, hb, hw⟩ := exists_close_clip ha w (div_pos hε h2)
  refine norm_approximation (S.topologicalClosure.smul_mem (clip_mem hb) (r * 2)) ?_ ?_
  · rw [norm_smul, Real.norm_of_nonneg h2.le]
    linarith only [mul_le_mul_of_nonneg_left (clip_norm b) h2.le, hl]
  intro v hv
  have hh := hw v hv
  rw [he]
  simp only [Near, star_smul, star_trivial, smul_apply, dist_smul₀, Real.norm_of_nonneg h2.le]
  exact ⟨(mul_lt_mul_of_pos_left hh.1 h2).trans_eq (mul_div_cancel₀ _ h2.ne'),
    (mul_lt_mul_of_pos_left hh.2 h2).trans_eq (mul_div_cancel₀ _ h2.ne')⟩

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
