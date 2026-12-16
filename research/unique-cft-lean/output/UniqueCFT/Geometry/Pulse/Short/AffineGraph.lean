module

public import UniqueCFT.Geometry.Pulse.Short.AffineRemote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict graph through a whole null seam determines both open
wedges on the graph. The seam may be unbounded. A uniform displacement
in ordinary time preserves all spacelike tests at a given point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Wedge Set

/-- A section containing a seam, without a condition at infinity. -/
structure Spans (σ : Slice) (g : Profile) : Prop where
  seam : ∀ x, profileEdge g x ∈ σ.graph

namespace Spans

variable {p q : Point} {σ : Slice} {g : Profile} (h : Spans σ g) (hq : q ∈ σ.graph)

include h hq

theorem test (hu : q.1 ≠ 0) (x : ℝ) : spacelike q (profileEdge g x) :=
  σ.separate hq (h.seam x) (fun he => hu (congrArg Prod.fst he))

theorem pos (hu : 0 < q.1) : q ∈ region g := by
  let c := (σ.speed : ℝ)
  let d := (1-c)*(q.1/2)
  have hc : 0 < 1-c := sub_pos.mpr σ.strict
  have hd : 0 < d := mul_pos hc (half_pos hu)
  let r := (q.1+d,q.2.1,q.2.2-d)
  refine region_anti (g := cover r) ?_ (future_subset _ (mem_future_earlier hu hd))
  intro x
  let v := profileEdge g x
  let D := dist (position q) (position v)
  have hₜ : |time q - time v| ≤ c*D := by
    rw [← Real.dist_eq,← show σ.height (position q) = time q from hq,
      ← show σ.height (position v) = time v from h.seam x]
    exact σ.lip.dist_le_mul _ _
  have hD : q.1/2 < D := by
    have he : |time q - time v| < D := (spacelike_dist _ _).mp (h.test hq hu.ne' x)
    have hy : |(position q).im - (position v).im| ≤ D := by
      rw [← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans_eq (dist_eq_norm _ _).symm
    have hv := (abs_le.mp hy).2
    have h₀ := (abs_lt.mp he).1
    simp only [position,time,v,profileEdge] at hv h₀
    linarith only [hv,h₀]
  have hs : spacelike r v := by
    have hr : position r = position q := by
      apply Complex.ext <;> simp only [r,position]
      ring
    have ht : time r = time q-d := by unfold r time; dsimp only; ring
    rw [spacelike_dist,hr,ht,sub_right_comm]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_of_pos hd]
    change _ + (1-c)*(q.1/2) < D
    linarith only [mul_lt_mul_of_pos_left hD hc,hₜ]
  change 0 < (r.1 - 0)*(r.2.2-g x)+(r.2.1-x)^2 at hs
  rw [sub_zero] at hs
  rw [cover,← sub_le_iff_le_add',le_div_iff₀ (show 0 < r.1 from add_pos hu hd)]
  linarith only [hs]

theorem neg (hu : q.1 < 0) : q ∈ opposite g := by
  have hh : Slice.Bound (reflect '' σ.graph) (reflect '' σ.graph) := by
    obtain ⟨K,hK,hb⟩ := σ.bound
    refine ⟨K,hK,?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hp := hb x hx y hy
    simp only [time,reflect,Slice.square] at hp ⊢
    linarith only [hp]
  obtain ⟨τ,ht⟩ := hh.slice
  have hk : Spans τ (-g) := by
    refine ⟨fun x => ht ⟨_,h.seam x,?_⟩⟩
    simp [profileEdge,reflect]
  exact hk.pos (ht (mem_image_of_mem _ hq)) (neg_pos.mpr hu)

theorem zero (hu : q.1 = 0) : q = profileEdge g q.2.1 := by
  by_contra he
  have hh := σ.separate hq (h.seam q.2.1) he
  simp [spacelike,profileEdge,hu] at hh

theorem above (hp : p ∈ region g) (hn : ¬spacelike p q) : 0 < q.1 := by
  rcases lt_trichotomy q.1 0 with hu|hu|hu
  · exact (hn (spacelike_opposite hp (h.neg hq hu))).elim
  · exact (hn ((h.zero hq hu).symm ▸ region_test hp q.2.1)).elim
  · exact hu

theorem below (hp : p ∈ opposite g) (hn : ¬spacelike p q) : q.1 < 0 := by
  rcases lt_trichotomy q.1 0 with hu|hu|hu
  · exact hu
  · exact (hn ((h.zero hq hu).symm ▸ opposite_test hp q.2.1)).elim
  · exact (hn (space_symm (spacelike_opposite (h.pos hq hu) hp))).elim

end Spans
end UniqueCFT.Geometry.Pulse.Short
end
