module

public import UniqueCFT.Geometry.Roll.ExteriorCover
import Mathlib.Tactic.Linarith

/-! One positive angular retreat works simultaneously on the compact
range of rear arcs for each fixed backward step. The compact parameter
set retains a witness disk, so it includes limiting contact points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric Filter
open scoped Topology

variable {x d ψ θ : ℝ} {z : ℂ}

theorem sweep_before (hp : 0 < ψ) (hz : z ∈ sweep d ψ) :
    ∃ φ ∈ Ico 0 ψ, dist z (center d φ) < 1 := by
  obtain ⟨θ,hθ,ht⟩ := hz
  rcases hθ.2.eq_or_lt with he|he
  · subst θ
    have ho : IsOpen {u | dist z (center d u) < 1} :=
      isOpen_lt (continuous_const.dist (continuous_center d)) continuous_const
    obtain ⟨φ,hφ,hv⟩ := ((show ∀ᶠ u in 𝓝[<] ψ, u ∈ Ioo 0 ψ from Ioo_mem_nhdsLT hp).and
      ((ho.eventually_mem ht).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨φ,⟨hφ.1.le,hφ.2⟩,hv⟩
  exact ⟨θ,⟨hθ.1,he⟩,ht⟩

abbrev Param := ℝ × ℝ × ℂ × ℝ

def arcs : Set Param :=
  (Icc (3/2) 3 ×ˢ Icc (3*π/8) (π/2) ×ˢ closedBall 0 7 ×ˢ Icc 0 (π/2)) ∩
  ({p | p.2.2.2 ≤ p.2.1} ∩ {p | p.2.2.1.re ≤ 0} ∩
    {p | dist p.2.2.1 (center p.1 p.2.2.2) ≤ 1})

theorem compact_arcs : IsCompact arcs := by
  have hc : Continuous (fun p : Param => center p.1 p.2.2.2) := by
    have h : Continuous (fun p : Param =>
        (-(p.1*sin p.2.2.2),p.1*(1-cos p.2.2.2))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h
  exact (isCompact_Icc.prod (isCompact_Icc.prod ((isCompact_closedBall _ _).prod
    isCompact_Icc))).inter_right (((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) continuous_const)).inter
      (isClosed_le ((show Continuous (fun p : Param => p.2.2.1) by fun_prop).dist hc)
        continuous_const))

theorem arc_inside (hx : x ∈ Ioo 0 (1/8)) {p : Param} (hp : p ∈ arcs) :
    ∃ φ ∈ Ico 0 p.2.1, dist (g (-x) p.2.2.1) (center p.1 φ) < 1 := by
  rcases p with ⟨d,ψ,z,θ⟩
  change (d,ψ,z,θ) ∈ arcs at hp
  obtain ⟨⟨hd,hψ,hz,hθ⟩,⟨hθ',hl⟩,ht⟩ := hp
  change d ∈ Icc (3/2) 3 at hd
  change ψ ∈ Icc (3*π/8) (π/2) at hψ
  change z ∈ closedBall (0:ℂ) 7 at hz
  change θ ∈ Icc 0 (π/2) at hθ
  change θ ≤ ψ at hθ'
  change z.re ≤ 0 at hl
  change dist z (center d θ) ≤ 1 at ht
  have hd' : 0 < d := by linarith only [hd.1]
  have hp' : 0 < ψ := by linarith only [hψ.1,pi_pos]
  have hn : (1+(-x:ℝ)*z : ℂ) ≠ 0 := by
    apply g_den
    rw [abs_neg,abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) hx.1.le).trans_lt
      (by linarith only [hx.2])
  apply sweep_before hp'
  rcases hθ.1.eq_or_lt with he|he
  · rw [← he,center_zero,dist_zero_right] at ht
    have ha : |(-x)| < 1 := by rw [abs_neg,abs_of_pos hx.1]; linarith only [hx.2]
    exact contact_inside hd' hp' (le_of_not_gt fun h => ht.not_gt ((g_out ha hn).mp h))
      ((shift_left hx hl hn).trans_lt (neg_lt_zero.mpr hx.1))
  obtain ⟨φ,hφ,hv⟩ := inverse_disk hd' ⟨he,by linarith only [hθ.2,pi_pos]⟩
    ⟨hx.1,by linarith only [hx.2]⟩ ht hn
  exact ⟨φ,⟨hφ.1.le,hφ.2.trans hθ'⟩,hv⟩

def early (x : ℝ) : Set (ℝ × Param) :=
  {p | (1+(-x:ℝ)*p.2.2.2.1 : ℂ) ≠ 0 ∧
    ∃ φ : ℝ, 0 ≤ φ ∧ φ < p.2.2.1-p.1 ∧ dist (g (-x) p.2.2.2.1) (center p.2.1 φ) < 1}

theorem early_open (x : ℝ) : IsOpen (early x) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hn,φ,hφ,hp,ht⟩
  have hc : Continuous (fun q : ℝ × Param => q.2.2.2.1) := by fun_prop
  have hg := (g_continuousAt hn).tendsto.comp (hc.tendsto p)
  have hcen : Continuous (fun q : ℝ × Param => center q.2.1 φ) := by
    have h : Continuous (fun q : ℝ × Param =>
        (-(q.2.1*sin φ),q.2.1*(1-cos φ))) := by fun_prop
    exact Complex.equivRealProdCLM.symm.continuous.comp h
  have hd : Continuous (fun q : ℝ × Param => (1+(-x:ℝ)*q.2.2.2.1 : ℂ)) := by fun_prop
  have hs : Continuous (fun q : ℝ × Param => q.2.2.1-q.1) := by fun_prop
  filter_upwards [(hd.continuousAt (x := p)).eventually_ne hn,
    (hs.tendsto p).eventually_const_lt hp,
    (hg.dist (hcen.tendsto p)).eventually_lt_const ht] with q h₁ h₂ h₃
  exact ⟨h₁,φ,hφ,h₂,h₃⟩

theorem inverse_rear_uniform (hx : x ∈ Ioo 0 (1/8)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d ∈ Icc (3/2) 3, ∀ ψ ∈ Icc (3*π/8) (π/2),
      g (-x) '' closure (rear d ψ) ⊆ sweep d (ψ-δ) := by
  have hi : ({0} : Set ℝ) ×ˢ arcs ⊆ early x := by
    rintro ⟨t,p⟩ ⟨ht,hp⟩
    change t = 0 at ht
    subst t
    obtain ⟨φ,hφ,hv⟩ := arc_inside hx hp
    refine ⟨g_den ?_,φ,hφ.1,by simpa using hφ.2,hv⟩
    rw [abs_neg,abs_of_pos hx.1]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hp.1.2.2.1) hx.1.le).trans_lt
      (by linarith only [hx.2])
  obtain ⟨U,V,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton compact_arcs
    (early_open x) hi
  obtain ⟨δ,hδ,hs⟩ := ((hu.eventually_mem (h₁ (mem_singleton _))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))) |>.and self_mem_nhdsWithin).exists
  refine ⟨δ,hs,?_⟩
  intro d hd ψ hp
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨θ,hθ,ht⟩ := rear_witness hz
  have ha : (d,ψ,z,θ) ∈ arcs := ⟨⟨hd,hp,mem_closedBall_zero_iff.mpr (rear_bound hd hz),
      hθ.1,hθ.2.trans hp.2⟩,⟨hθ.2,rear_left hd (by linarith only [hp.2,pi_pos]) hz⟩,ht⟩
  obtain ⟨_,φ,hφ,he,hv⟩ := h₃ (a := (δ,d,ψ,z,θ)) ⟨hδ,h₂ ha⟩
  exact ⟨φ,⟨hφ,he.le⟩,hv⟩

end UniqueCFT.Geometry.Roll
end
