module

public import UniqueCFT.Geometry.Pulse.AnchorBox
public import UniqueCFT.Geometry.Pulse.Short.AnnularSection
import Mathlib.Tactic.Linarith

/-! The larger rectangle in the projection hypothesis gives room for
twice the absolute value of a signed remote profile. Move each test
point towards the remote support and double its vertical coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.Remote

open Wedge Set

variable {w : ℝ} {f g : Profile} (h : Remote w g)

include h

theorem project_abs {x a b : ℝ} (ha : |a| ≤ 2*w) (hb : 0 ≤ b)
    (hb' : b ≤ 2*w) (hx : g x ≠ 0) :
    0 < b*(b-|g x|) + (a-x)^2 := by
  rcases le_total 0 (g x) with hg|hg
  · rw [abs_of_nonneg hg]
    simpa only [spacelike,plane,sub_zero] using
      h.project ⟨a,b⟩ ha (by simpa only [abs_of_nonneg hb]) x hx
  rw [abs_of_nonpos hg]
  have hs := h.project ⟨a,-b⟩ ha (by simpa only [abs_neg,abs_of_nonneg hb]) x hx
  simp only [spacelike,plane,sub_zero] at hs
  linarith only [hs]

theorem project_double {x : ℝ} (hx : 3*w ≤ |x|) {z : ℂ}
    (hz : z ∈ closure (box w)) :
    0 < Slice.square (0,x,2*|g x|) (plane z) := by
  rw [box_closed h.pos] at hz
  obtain ⟨ha,hb⟩ := abs_le.mp hz.1
  have hw := h.pos
  by_cases he : g x = 0
  · have hd : x-z.re ≠ 0 := sub_ne_zero.mpr fun hh => by
      rw [hh] at hx
      linarith only [hx,hz.1,hw]
    simp only [Slice.square,plane,he,abs_zero,mul_zero]
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (sq_pos_of_ne_zero hd)
  have h₀ : 0 ≤ 2*z.im := by linarith only [hz.2.1]
  have h₁ : 2*z.im ≤ 2*w := by linarith only [hz.2.2]
  have h₂ := pow_le_pow_left₀ hz.2.1 hz.2.2 2
  simp only [Slice.square,plane]
  rcases le_abs.mp hx with hp|hn
  · have hp' : |z.re+w| ≤ 2*w := abs_le.mpr
      ⟨by linarith only [ha,hw],by linarith only [hb]⟩
    have hs := h.project_abs hp' h₀ h₁ he
    linarith only [hs,h₂,mul_le_mul_of_nonneg_left
      (show 2*w ≤ x-z.re by linarith only [hp,hb]) hw.le]
  · have hn' : |z.re-w| ≤ 2*w := abs_le.mpr
      ⟨by linarith only [ha],by linarith only [hb,hw]⟩
    have hs := h.project_abs hn' h₀ h₁ he
    linarith only [hs,h₂,mul_le_mul_of_nonneg_left
      (show 2*w ≤ z.re-x by linarith only [hn,ha]) hw.le]

theorem double_margin :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, 0 < 2*|g x| → ∀ z ∈ closure (box w),
      ε ≤ Slice.square (0,x,2*|g x|) (plane z) := by
  obtain ⟨R,_,hr⟩ := h.compact
  let A := Icc (-R) R ∩ {x : ℝ | 3*w ≤ |x|}
  have ha : IsCompact A :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_id.abs)
  have hb : IsCompact (closure (box w)) := (bounded_rectangle _ _ _).isCompact_closure
  let F (p : ℝ × ℂ) := Slice.square (0,p.1,2*|g p.1|) (plane p.2)
  have hc : Continuous F := by
    let b : ℝ → ℝ := g
    have hg : Continuous b := h.continuous
    change Continuous (fun p : ℝ × ℂ =>
      (0-p.2.im)*(2*|b p.1|-p.2.im)+(p.1-p.2.re)^2)
    fun_prop
  have ht (x : ℝ) (hx : 0 < 2*|g x|) : x ∈ A := by
    have hn : g x ≠ 0 := fun he => by simp [he] at hx
    exact ⟨abs_le.mp (le_of_not_ge (fun hs => hn (hr _ hs))),
      le_of_not_ge (fun hs => hn (h.flat _ hs))⟩
  rcases (A ×ˢ closure (box w)).eq_empty_or_nonempty with hn|hn
  · refine ⟨1,one_pos,fun x hx z hz => ?_⟩
    exact (show (x,z) ∈ (∅ : Set (ℝ × ℂ)) from hn ▸
      (show (x,z) ∈ A ×ˢ closure (box w) from ⟨ht x hx,hz⟩)).elim
  obtain ⟨p,hp,hm⟩ := (ha.prod hb).exists_isMinOn hn hc.continuousOn
  exact ⟨F p,h.project_double hp.1.2 hp.2,fun x hx z hz => hm (show
    (x,z) ∈ A ×ˢ closure (box w) from ⟨ht x hx,hz⟩)⟩

theorem anchor (hf : Inner w f) :
    Anchor (-w) w w (w/3) f (fun x => 2*|g x|) := by
  have hw := h.pos
  obtain ⟨M,hM⟩ := h.bounded
  refine ⟨by linarith only [hw],by linarith only [hw],by linarith only [hw],?_,?_,?_,
    ⟨2*M,fun x => by linarith only [hM x]⟩,h.double_margin⟩
  · intro x hx
    obtain ⟨hl,hr⟩ := abs_le.mp (hf.support x hx.ne')
    exact ⟨by linarith only [hl,hw],by linarith only [hr,hw]⟩
  · intro x hx
    have he : 3*w < |x| := lt_of_not_ge fun hl => by simp [h.flat x hl] at hx
    rcases lt_abs.mp he with hp|hn
    · exact .inr (by linarith only [hp,hw])
    · exact .inl (by linarith only [hn,hw])
  · exact fun x => by linarith only [hf.height x,hw]

end UniqueCFT.Geometry.Pulse.Short.Remote
end
