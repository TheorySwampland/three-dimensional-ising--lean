module

public import UniqueCFT.Geometry.Pulse.Station.Bound
public import UniqueCFT.Geometry.Pulse.AnchorShadow
public import UniqueCFT.Geometry.Pulse.RailPiece
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A boundary on a strict section can be carried from one inertial
chart to another. The bound changes with the chart but remains strict. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Set

variable {U V : Set Point} {R : ℝ}

private theorem time_estimate (a b c q x u K : ℝ)
    (ht : ((u-q)/2)^2 ≤ K*(q*u+x^2)) (hs : 0 ≤ q*u+x^2) :
    (a*q+b*x+c*u)^2 ≤ (1+3*(a^2+b^2+c^2)*(4*K+2))*(q*u+x^2) := by
  have hu : q^2+x^2+u^2 ≤ (4*K+2)*(q*u+x^2) := by
    linarith only [ht,sq_nonneg x]
  have h := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 3*(a^2+b^2+c^2))
  linarith only [h,hs,sq_nonneg (a*q-b*x),sq_nonneg (a*q-c*u),sq_nonneg (b*x-c*u),
    sq_nonneg (a*x),sq_nonneg (a*u),sq_nonneg (b*q),sq_nonneg (b*u),sq_nonneg (c*q),sq_nonneg (c*x)]

theorem Bound.transform (h : Bound U V) (F : Point → Point)
    (hs : ∀ p q, square (F p) (F q) = square p q)
    (a b c : ℝ) (ht : ∀ p q, time (F p) - time (F q) =
      a*(p.1-q.1) + b*(p.2.1-q.2.1) + c*(p.2.2-q.2.2)) :
    Bound (F '' U) (F '' V) := by
  obtain ⟨K,hK,h⟩ := h
  refine ⟨1+3*(a^2+b^2+c^2)*(4*K+2),by positivity,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have he := h p hp q hq
  have hn := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans he) hK
  rw [ht,hs]
  refine time_estimate _ _ _ _ _ _ K ?_ hn
  rwa [show (p.2.2-q.2.2-(p.1-q.1))/2 = time p-time q by unfold time; ring]

theorem Bound.moved (h : Bound U V) (a b c : ℝ) :
    Bound (move a b c '' U) (move a b c '' V) := by
  apply h.transform _ _ (-1/2) b ((1+b^2)/2)
  · intro p q
    simp only [time,move]
    ring
  intro p q
  simp only [square,move]
  ring

/-- Every strict section through the indicated boundary sees the
causal trace of the open set inside the same set. -/
def Enclosed (U : Set Point) : Prop :=
  ∃ E, Bound E E ∧ Disjoint U E ∧ ∀ f : Slice, E ⊆ f.graph → f.StableOn U

theorem enclosed_body {a : RailPiece R} (ha : a.Regular)
    (hb : Bound a.border a.border) : Enclosed a.body :=
  ⟨a.border,hb,disjoint_left.mpr (fun _ hz he => ha.edge_excluded he hz.1),
    fun _ hf _ hx _ hy hn => ha.graph_mem hf hy (ha.causal hf hx hy hn)⟩

theorem Enclosed.chart (h : Enclosed U) (F : Point ≃ₜ Point)
    (hs : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hf : ∀ V, Bound V V → Bound (F '' V) (F '' V))
    (hg : ∀ V, Bound V V → Bound (F.symm '' V) (F.symm '' V)) :
    Enclosed (F '' U) := by
  obtain ⟨E,he,hd,hm⟩ := h
  refine ⟨F '' E,hf _ he,Set.disjoint_image_of_injective F.injective hd,?_⟩
  intro f hE
  obtain ⟨g,hg⟩ := (hg f.graph f.bound).slice
  have hgt : E ⊆ g.graph := fun z hz => hg ⟨F z,hE (mem_image_of_mem _ hz),F.symm_apply_apply z⟩
  rintro _ ⟨x,hx,rfl⟩ y hy hn
  refine ⟨F.symm y,hm g hgt x hx (F.symm y) (hg (mem_image_of_mem _ hy)) ?_,F.apply_symm_apply y⟩
  rwa [← hs,F.apply_symm_apply]

end UniqueCFT.Geometry.Pulse.Slice
end
