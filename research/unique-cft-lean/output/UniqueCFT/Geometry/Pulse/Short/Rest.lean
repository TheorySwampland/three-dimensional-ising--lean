module

public import UniqueCFT.Geometry.Pulse.Short.AnnularSection
public import UniqueCFT.Geometry.Pulse.Short.Bracket
public import UniqueCFT.Geometry.Pulse.RailReserve
import Mathlib.Tactic.Linarith

/-! A remote exterior admits a compact-test exhaustion on the same
global section. A change inside the rectangle does not move its exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set Metric

variable {w : ℝ} {f g : Profile} {q : Point} {z : ℂ} {t : Slice}

def leftover (w : ℝ) (g : Profile) := region g ∩ outside w

theorem outside_open (w : ℝ) : IsOpen (outside w) :=
  isOpen_develop isClosed_closure.isOpen_compl

theorem leftover_open (w : ℝ) (g : Profile) : IsOpen (leftover w g) :=
  (isOpen_region _).inter (outside_open w)

theorem Inner.zero (hw : 0 < w) : Inner w 0 :=
  ⟨Regular.zero,hw,le_rfl,fun _ => (div_pos hw (by norm_num)).le,fun _ he => (he rfl).elim⟩

theorem Small.compact (k : Small w f) : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → f x = 0 :=
  ⟨w,k.pos,fun x hx => by_contra fun he => by linarith only [k.support x he,hx,k.pos]⟩

theorem Small.sum_compact (k : Small w f) (h : Remote w g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → (g+f) x = 0 := by
  obtain ⟨u,hu,hg⟩ := h.compact
  obtain ⟨v,_,hf⟩ := k.compact
  refine ⟨max u v,hu.trans_le (le_max_left _ _),fun x hx => ?_⟩
  rw [Pi.add_apply,hg x ((le_max_left _ _).trans hx),hf x ((le_max_right _ _).trans hx),
    add_zero]

theorem Small.sum_subquadratic (k : Small w f) (h : Remote w g) : Subquadratic (g+f) := by
  obtain ⟨M,hM⟩ := h.bounded
  exact Subquadratic.of_bounded (M := M+w/64) fun x =>
    (abs_add_le _ _).trans (add_le_add (hM x) (k.bounded x))

theorem Remote.retain (h : Remote w g) (k : Small w f) :
    leftover w g ⊆ region (g+f) := by
  obtain ⟨_,c,_,hc,_,hle,_⟩ := k.bracket one_pos
  intro p hp
  exact region_anti (add_le_add_right hle g) (h.retained hc hp.2 hp.1)

theorem Remote.rest_on_section (h : Remote w g) :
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

theorem Remote.reserve (h : Remote w g) : PlaneReserve (leftover w g) := by
  obtain ⟨M,hM⟩ := h.bounded
  intro R
  let z : ℂ := ⟨R+1,max M w + 1⟩
  have ht : w < z.im := (le_max_right _ _).trans_lt (lt_add_one _)
  have hv : M < z.im := (le_max_left _ _).trans_lt (lt_add_one _)
  refine ⟨z,(lt_add_one R).trans_le ((le_abs_self z.re).trans (Complex.abs_re_le_norm z)),
    mem_region_of_bound (M := M) (fun x => (le_abs_self _).trans (hM x)) (h.pos.trans ht) hv,?_⟩
  change z ∈ plane ⁻¹' develop (closure (box w))ᶜ
  rw [plane_develop,box_closed h.pos]
  exact fun hz => ht.not_ge hz.2.2

theorem Remote.annulus (h : Remote w g) (hz : z ∈ Short.annulus w) (hu : 0 < z.im) :
    plane z ∈ region g := by
  refine compact_region h.continuous h.compact hu (fun x => ?_)
  by_cases he : g x = 0
  · simp only [profileEdge,spacelike,plane,he,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos hu hu) (sq_nonneg _)
  exact h.project _ ((Complex.abs_re_le_norm z).trans hz.2)
    ((Complex.abs_im_le_norm z).trans hz.2) x he

theorem Small.annulus (k : Small w f) (hz : z ∈ Short.annulus w) (hu : 0 < z.im) :
    plane z ∈ region f := by
  obtain ⟨_,c,_,hc,_,hle,_⟩ := k.bracket one_pos
  refine region_anti hle (compact_region hc.continuous hc.compact hu (fun x => ?_))
  by_cases he : c x = 0
  · simp only [profileEdge,spacelike,plane,he,sub_zero]
    exact add_pos_of_pos_of_nonneg (mul_pos hu hu) (sq_nonneg _)
  exact hc.far he hz.1

end UniqueCFT.Geometry.Pulse.Short
end
