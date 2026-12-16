module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-! A finite set of points with one bounded target admits an optimal
simultaneous Lipschitz selection. No other target needs to be bounded. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set Metric Finset
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Nonempty ι] {x w : ι → E} {S : ι → Set E} {D : ℝ}

def length (x w : ι → E) : ℝ :=
  univ.sup' univ_nonempty (fun p : ι × ι => ‖w p.1-w p.2‖/‖x p.1-x p.2‖)

omit [NormedSpace ℝ E] in
theorem le_length (x w : ι → E) (i j : ι) :
    ‖w i-w j‖/‖x i-x j‖ ≤ length x w :=
  le_sup' (fun p : ι × ι => ‖w p.1-w p.2‖/‖x p.1-x p.2‖) (mem_univ (i,j))

omit [NormedSpace ℝ E] in
theorem length_nonneg (x w : ι → E) : 0 ≤ length x w := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (le_length x w i i)

omit [NormedSpace ℝ E] in
theorem length_continuous (x : ι → E) : Continuous (length x) := by
  let f (a : ι × ι) (w : ι → E) := ‖w a.1-w a.2‖/‖x a.1-x a.2‖
  exact Continuous.finset_sup'_apply (f := f) univ_nonempty fun i _ =>
    (((continuous_apply i.1).sub (continuous_apply i.2)).norm.div_const _)

omit [NormedSpace ℝ E] in
theorem controlled (hx : Function.Injective x) (w : ι → E) (i j : ι) :
    ‖w i-w j‖ ≤ length x w * ‖x i-x j‖ := by
  by_cases he : i=j
  · simp [he]
  exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne he)))).mp (le_length x w i j)

omit [NormedSpace ℝ E] in
theorem length_lt (hx : Function.Injective x) (hd : 0 < D)
    (h : ∀ i j,i ≠ j → ‖w i-w j‖ < D*‖x i-x j‖) :
    length x w < D := by
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun p : ι × ι => ‖w p.1-w p.2‖/‖x p.1-x p.2‖)
  rw [length,he]
  by_cases hh : i=j
  · simpa [hh] using hd
  exact (div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne hh)))).mpr (h i j hh)

theorem optimal [FiniteDimensional ℝ E] (hx : Function.Injective x)
    (hs : ∀ i,IsClosed (S i)) (hn : ∀ i,(S i).Nonempty)
    (h₀ : ∃ i,Bornology.IsBounded (S i)) :
    ∃ w : ι → E, (∀ i,w i ∈ S i) ∧ ∀ z : ι → E,(∀ i,z i ∈ S i) → length x w ≤ length x z := by
  obtain ⟨i₀,hb⟩ := h₀
  obtain ⟨r,hr⟩ := hb.subset_closedBall (0:E)
  choose u hu using hn
  let K : Set (ι → E) := {z | ∀ i,z i ∈ S i} ∩ {z | length x z ≤ length x u}
  have hc : IsClosed K := by
    rw [show K = (⋂ i,(fun z : ι → E => z i) ⁻¹' S i) ∩ {z | length x z ≤ length x u} by
          ext z; simp [K]]
    exact (isClosed_iInter fun i => (hs i).preimage (continuous_apply i)).inter
      (isClosed_le (length_continuous x) continuous_const)
  let T i := closedBall (0:E) (length x u*‖x i-x i₀‖+r)
  have hk : IsCompact K := by
    apply (isCompact_univ_pi (s := T) fun i => isCompact_closedBall _ _).of_isClosed_subset hc
    intro z hz i _
    apply mem_closedBall_zero_iff.mpr
    have h := norm_sub_norm_le (z i) (z i₀)
    have ht := (controlled hx z i i₀).trans
      (mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _))
    exact (sub_le_iff_le_add.mp (h.trans ht)).trans (add_le_add_right
      (mem_closedBall_zero_iff.mp (hr (hz.1 i₀))) _)
  obtain ⟨w,hw,hm⟩ := hk.exists_isMinOn ⟨u,hu,le_refl (length x u)⟩ (length_continuous x).continuousOn
  refine ⟨w,hw.1,fun z hz => ?_⟩
  rcases le_total (length x z) (length x u) with h|h
  · exact hm ⟨hz,h⟩
  exact hw.2.trans h

end UniqueCFT.Rigidity.Velocity.Edge
end
