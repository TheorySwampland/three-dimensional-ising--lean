module

public import UniqueCFT.Geometry.Pulse.TiltSeam
import Mathlib.Tactic.Linarith

/-!
# A bounded neighborhood of a compact vertical panel

The neighborhood is controlled in the physical null coordinates.
A tilted planar strip with sufficiently small scale has its entire
development inside this neighborhood, as seen from the two feet.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Set Filter Metric
open scoped Topology

variable {a L b c d r t u : ℝ} {s : Rails a L} {U : Set Point}

def panel (s : Rails a L) (b c d t : ℝ) : Set Point :=
  {p | |p.1| ≤ t ∧ b-t ≤ p.2.1 ∧ p.2.1 ≤ c+t ∧ d-t ≤ p.2.2 ∧ p.2.2 ≤ s.g p.2.1+t}

theorem panel_neighborhood (ho : IsOpen U)
    (hu : ∀ x ∈ Icc b c, ∀ y ∈ Icc d (s.g x), (0,x,y) ∈ U) :
    ∃ t : ℝ, 0 < t ∧ s.panel b c d t ⊆ U := by
  obtain ⟨M,hM⟩ := s.bounded_g
  let D := Icc (-1 : ℝ) 1 ×ˢ Icc (b-1) (c+1) ×ˢ Icc (d-1) (M+1)
  have hk : IsCompact D := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have he : IsClosed {w : ℝ × Point | w.2 ∈ s.panel b c d w.1} := by
    have h := s.g_cont
    simp only [panel,mem_ofPred_eq]
    simp only [ofPred_and]
    repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)
  have hv : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ D, p ∉ s.panel b c d t ∨ p ∈ U := by
    apply hk.eventually_forall_of_forall_eventually
    intro p _
    apply (he.isOpen_compl.union (ho.preimage (continuous_snd (X := ℝ)))).eventually_mem
    apply or_iff_not_imp_left.mpr
    intro h
    have h' : p ∈ s.panel b c d 0 := of_not_not h
    simp only [panel,mem_ofPred_eq,abs_nonpos_iff,sub_zero,add_zero] at h'
    obtain ⟨hp,hb,hc,hd,hg⟩ := h'
    have hh := hu p.2.1 ⟨hb,hc⟩ p.2.2 ⟨hd,hg⟩
    rwa [← hp] at hh
  obtain ⟨t,ht,ht',ht''⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (show (0:ℝ) < 1 by exact zero_lt_one)).and hv).filter_mono
      nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ ∀ p ∈ D, p ∉ s.panel b c d t ∨ p ∈ U).exists
  refine ⟨t,ht,fun p hp => (ht'' p ?_).resolve_left (not_not.mpr hp)⟩
  obtain ⟨ha,hb,hc,hd,hg⟩ := hp
  have hm := (le_abs_self _).trans (hM p.2.1)
  exact ⟨abs_le.mp (ha.trans ht'.le),⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def strip (s : Rails a L) (b c d r t : ℝ) : Set ℂ :=
  {z | b-t < z.re ∧ z.re < c+t ∧ -t < z.im/r ∧ z.im/r < s.g z.re-d+t}

theorem open_strip (s : Rails a L) (b c d r t : ℝ) : IsOpen (s.strip b c d r t) := by
  have h := s.g_cont
  simp only [strip,ofPred_and]
  repeat' first | apply IsOpen.inter | exact isOpen_lt (by fun_prop) (by fun_prop)

theorem closure_strip (s : Rails a L) (b c d r t : ℝ) :
    closure (s.strip b c d r t) ⊆
      {z : ℂ | b-t ≤ z.re ∧ z.re ≤ c+t ∧ -t ≤ z.im/r ∧ z.im/r ≤ s.g z.re-d+t} := by
  apply closure_minimal
  · rintro _ ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨h₁.le,h₂.le,h₃.le,h₄.le⟩
  have h := s.g_cont
  simp only [ofPred_and]
  repeat' first | apply IsClosed.inter | exact isClosed_le (by fun_prop) (by fun_prop)

theorem strip_nested (s : Rails a L) (b c d r : ℝ) (ht : t < u) :
    closure (s.strip b c d r t) ⊆ s.strip b c d r u := by
  intro z hz
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.closure_strip _ _ _ _ _ hz
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem compact_strip (s : Rails a L) (b c d : ℝ) (hr : 0 < r) (t : ℝ) :
    IsCompact (closure (s.strip b c d r t)) := by
  obtain ⟨M,hM⟩ := s.bounded_g
  apply isCompact_of_isClosed_isBounded isClosed_closure
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max (-(b-t)) (c+t) + max (t*r) ((M-d+t)*r),fun z hz => ?_⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := s.closure_strip _ _ _ _ _ hz
  have hu := (le_div_iff₀ hr).mp h₃
  have hv := (div_le_iff₀ hr).mp h₄
  have hh := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hM z.re)) hr.le
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add ?_ ?_)
  · exact abs_le.mpr ⟨by linarith only [h₁,le_max_left (-(b-t)) (c+t)],
      h₂.trans (le_max_right _ _)⟩
  · exact abs_le.mpr ⟨by linarith only [hu,le_max_left (t*r) ((M-d+t)*r)],
      le_trans (by linarith only [hv,hh] : z.im ≤ (M-d+t)*r) (le_max_right _ _)⟩

theorem strip_inside (hr : 0 < r) (ht : 0 < t)
    (hq : ∀ x, r^2 * (s.g x-d+t) ≤ t) (hr' : r ≤ 1) :
    tilt hr d '' develop (s.strip b c d r t) ⊆ s.panel b c d t := by
  rintro _ ⟨p,hp,rfl⟩
  obtain ⟨hx,hy,hu,hv⟩ := hp (foot_mem p)
  have h₁ : -t < p.1/r := (hp (otherFoot_mem p)).2.2.1
  have h₂ : p.1/r < s.g p.2.1-d+t := (hp (otherFoot_mem p)).2.2.2
  rw [lt_div_iff₀ hr] at h₁
  rw [div_lt_iff₀ hr] at h₂
  have h₃ := mul_le_of_le_one_right ht.le (pow_le_one₀ hr.le hr' (n := 2))
  have h₄ := mul_lt_mul_of_pos_left h₁ hr
  have h₅ := mul_lt_mul_of_pos_left h₂ hr
  refine ⟨abs_le.mpr ⟨?_,?_⟩,hx.le,hy.le,?_,?_⟩
  · change -t ≤ r*p.1
    linarith only [h₃,h₄]
  · change r*p.1 ≤ t
    linarith only [h₅,hq p.2.1]
  · change d-t ≤ p.2.2/r+d
    change -t < p.2.2/r at hu
    linarith only [hu]
  · change p.2.2/r+d ≤ s.g p.2.1+t
    change p.2.2/r < s.g p.2.1-d+t at hv
    linarith only [hv]

end UniqueCFT.Geometry.Pulse.Rails
end
