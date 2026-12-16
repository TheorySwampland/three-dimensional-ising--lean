module

public import UniqueCFT.Geometry.Pulse.SeamFrame
public import UniqueCFT.Geometry.Pulse.SliceFit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A slice adapted to the tilted frame of a seam

In the tilted coordinates the first seam still has constant first
null coordinate and bounded time. It can therefore be embedded in a
global graph that brings all causal contacts from a prescribed compact
set strictly into the desired development.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Rails

open Wedge Metric Set

variable {r c a L : ℝ} {s : Rails a L}

theorem closed_firstEdge (s : Rails a L) : IsClosed s.firstEdge := by
  have he : s.firstEdge = {p | p.1 = 0} ∩ {p | p.2.2 = s.g p.2.1} := by
    ext p
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨rfl,rfl⟩
    rintro ⟨h₁,h₂⟩
    exact ⟨p.2.1,Prod.ext h₁.symm (Prod.ext rfl h₂.symm)⟩
  rw [he]
  exact (isClosed_eq continuous_fst continuous_const).inter
    (isClosed_eq (continuous_snd.comp continuous_snd)
      (s.g_cont.comp (continuous_fst.comp continuous_snd)))

theorem times_bounded (s : Rails a L) (hr : 0 < r) (c : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ (seamFrame a hr c).symm '' s.firstEdge, |time p| ≤ M := by
  obtain ⟨u,hu⟩ := s.bounded_g
  let M := (r * (u+|c|) + |a/r|) / 2
  have hp := (abs_nonneg _).trans (hu 0)
  have hm : 0 ≤ M := div_nonneg (add_nonneg
    (mul_nonneg hr.le (add_nonneg hp (abs_nonneg _))) (abs_nonneg _)) zero_le_two
  refine ⟨M,hm,?_⟩
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rw [seamFrame_first]
  change |(r*(-s.g x-c)-a/r)/2| ≤ M
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_div_of_nonneg_right _ two_pos.le
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  rw [abs_mul,abs_of_pos hr]
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact (abs_sub _ _).trans (add_le_add (by simpa using hu x) le_rfl)

theorem Guarded.tilt_slice (hs : s.Guarded) (hr : 0 < r) (c : ℝ) :
    ∃ f : Slice, (seamFrame a hr c).symm '' s.firstEdge ⊆ f.graph := by
  obtain ⟨C,hC⟩ := hs.upper
  refine Slice.minkowski (sq_nonneg (r*C)) ?_
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ _ ⟨_,⟨y,rfl⟩,rfl⟩
  rw [seamFrame_first,seamFrame_first]
  have he := pow_le_pow_left₀ (abs_nonneg _) (hC x y) 2
  rw [sq_abs,mul_pow,sq_abs] at he
  simp only [time, sub_self, zero_mul, zero_add]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),sq_nonneg (r*(s.g x - s.g y))]

theorem Guarded.fit (hs : s.Guarded) (hr : 0 < r) (c : ℝ) {B : Set ℂ}
    (ho : IsOpen B) (ha : (seamFrame a hr c).symm '' s.firstEdge ⊆ develop B)
    {K : Set Point} (hk : IsCompact K) (hi : K ⊆ develop B) :
    ∃ f : Slice, (seamFrame a hr c).symm '' s.firstEdge ⊆ f.graph ∧
      {q ∈ f.graph | ∃ p ∈ K, ¬spacelike p q} ⊆ develop B := by
  obtain ⟨f,hf⟩ := hs.tilt_slice hr c
  obtain ⟨M,hM,ht⟩ := s.times_bounded hr c
  exact f.fit hf ((seamFrame a hr c).symm.isClosedMap _ s.closed_firstEdge)
    hM ht ho ha hk hi

end UniqueCFT.Geometry.Pulse.Rails
end
