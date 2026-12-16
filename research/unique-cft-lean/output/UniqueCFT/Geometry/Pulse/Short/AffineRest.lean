module

public import UniqueCFT.Geometry.Pulse.Short.AffineSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The annular section for an unbounded remote profile. On its
central chart only the inner profile contributes. Outside the fixed
rectangle the inner displacement makes no change to the region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short.AffineRemote

open Wedge Set

variable {w : ℝ} {f g : Profile} {q : Point} {z : ℂ} {σ : Slice}
    (h : AffineRemote w g)

include h

theorem sum_subquadratic (k : Small w f) : Subquadratic (g+f) := by
  intro ε he
  obtain ⟨r,hr⟩ := h.subquadratic (ε/2) (half_pos he)
  obtain ⟨s,hs⟩ := k.subquadratic (ε/2) (half_pos he)
  refine ⟨max r s,fun x hx => ?_⟩
  exact (abs_add_le _ _).trans ((add_le_add (hr x ((le_max_left _ _).trans hx))
    (hs x ((le_max_right _ _).trans hx))).trans_eq (by rw [← add_mul, add_halves]))

theorem retain (k : Small w f) : leftover w g ⊆ region (g+f) := by
  obtain ⟨_,c,_,hc,_,hle,_⟩ := k.bracket one_pos
  refine interior_maximal ?_ (leftover_open _ _)
  intro p hp
  refine ⟨pos_of_mem hp.1,fun x => ?_⟩
  by_cases he : c x = 0
  · have hf : f x = 0 := ((hle x).trans_eq he).antisymm (k.nonneg x)
    rw [Pi.add_apply,hf,add_zero]
    exact le_cover hp.1 _
  have hx := hc.support x he
  have hz := h.flat x (by linarith only [hx,h.pos])
  have hs := spacelike_develop disjoint_compl_left
    hp.2 (hc.inside he)
  rw [Pi.add_apply,hz,zero_add]
  refine (hle x).trans ?_
  rw [cover,← sub_le_iff_le_add',le_div_iff₀ (pos_of_mem hp.1)]
  simp only [spacelike,profileEdge,sub_zero] at hs
  linarith only [hs]

theorem center_test (k : Inner w f) (hq : q ∈ center w)
    (ht : Spans σ (g+f)) (he : q ∈ σ.graph) (hu : q.1 ≠ 0) (x : ℝ) :
    spacelike q (profileEdge f x) := by
  by_cases hx : g x = 0
  · simpa only [profileEdge,Pi.add_apply,hx,zero_add] using ht.test he hu x
  have hy := lt_of_not_ge fun hh => hx (h.flat _ hh)
  have hf := k.zero_far hy
  by_contra hh
  have hm : (⟨x,0⟩ : ℂ) ∈ shadow q := by
    rw [mem_shadow]
    simpa only [profileEdge,hf,plane] using hh
  have hv : |x| < w/2 := (Complex.abs_re_le_norm _).trans_lt (hq hm)
  linarith only [hv,hy,h.pos]

theorem center_forward (k : Inner w f) (hq : q ∈ center w)
    (ht : Spans σ (g+f)) (he : q ∈ σ.graph) (hu : 0 < q.1) :
    q ∈ region f ∩ develop (box w) := by
  have hr := compact_region k.continuous k.compact hu (h.center_test k hq ht he hu.ne')
  have hb : q ∈ develop (above 0) := by
    rw [develop_above_plane]
    have hh := lt_cover hr q.2.1
    simp only [cover,sub_self,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at hh
    exact ⟨hu,(k.nonneg _).trans_lt hh⟩
  refine ⟨hr,fun z hz => ?_⟩
  have h₁ : |z.re| < w/2 := (Complex.abs_re_le_norm z).trans_lt (hq hz)
  have h₂ : z.im < w/2 :=
    ((le_abs_self _).trans (Complex.abs_im_le_norm z)).trans_lt (hq hz)
  exact ⟨abs_lt.mp (by linarith only [h₁,h.pos]),hb hz,by linarith only [h₂,h.pos]⟩

theorem center_backward (k : Inner w f) (hq : q ∈ center w)
    (ht : Spans σ (g+f)) (he : q ∈ σ.graph) (hu : q.1 < 0) : q ∈ opposite f :=
  compact_opposite k.continuous k.compact hu (h.center_test k hq ht he hu.ne)

theorem rest_on_section :
    ∃ r : Slice, ∀ p ∈ leftover w g, ∀ q ∈ r.graph, ¬spacelike p q → q ∈ leftover w g := by
  obtain ⟨r,ht,ha⟩ := h.slice (Inner.zero h.pos)
  refine ⟨r,fun p hp q hq hn => ?_⟩
  have hg : p ∈ region (g+0) := by simpa only [add_zero] using hp.1
  have hu := ht.above hq hg hn
  refine ⟨by simpa only [add_zero] using ht.pos hq hu,?_⟩
  rcases section_split h.pos ha hq with he|he|⟨z,_,rfl⟩
  · exact he
  · have hd := (h.center_forward (Inner.zero h.pos) he ht hq hu).2
    exact (hn (spacelike_develop (disjoint_compl_left.mono_right subset_closure) hp.2 hd)).elim
  change z ∈ plane ⁻¹' develop (closure (box w))ᶜ
  rw [plane_develop]
  exact hp.2 (mem_shadow.mpr hn)

theorem annulus (hz : z ∈ Short.annulus w) (hu : 0 < z.im) : plane z ∈ region g := by
  obtain ⟨σ,ht,ha⟩ := h.slice (Inner.zero h.pos)
  rw [add_zero] at ht
  exact ht.pos (ha (mem_image_of_mem _ hz)) hu

end UniqueCFT.Geometry.Pulse.Short.AffineRemote
end
