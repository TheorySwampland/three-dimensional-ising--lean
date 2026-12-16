module

public import UniqueCFT.Entropy.Isolated.Mono
public import UniqueCFT.Entropy.Isolated.Tube
public import UniqueCFT.Entropy.Isolated.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize the finite single-color merge system in a centered strip.
The older marks belong to the left arm and miss the middle disk, while
the new mark is contained in the right arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open PulseWord.Algebra Sweep Set Metric
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z R L m d e g : ℝ} {F : ℕ → VonNeumannAlgebra H}

theorem tube_split (hm : Monotone M) (hs : CircleCover M R)
    (hu : x ≤ y) (hv : y ≤ z) :
    M (tube R x y) = join (M (diskAt R y)) (M (leftAt R y (y-x))) ∧
    M (tube R y z) = join (M (diskAt R y)) (M (rightAt R y (z-y))) ∧
    M (tube R x z) = join (M (tube R y z)) (M (leftAt R y (y-x))) := by
  rw [leftAt,rightAt,sub_sub_cancel,add_sub_cancel]
  have hd : diskAt R y ⊆ tube R y z := by
    rw [diskAt,← tube_singleton]; exact tube_mono le_rfl hv _
  refine ⟨hs.disk hm (isOpen_tube _ _ _) (window_tube _ _ _).bounded ?_,
    hs.disk hm (isOpen_tube _ _ _) (window_tube _ _ _).bounded hd,?_⟩
  · rw [← tube_singleton]; exact tube_mono hu le_rfl _
  · refine hs.glue hm (c := y) (isOpen_tube _ _ _) (isOpen_tube _ _ _)
      ((isOpen_tube _ _ _).sdiff isClosed_closedBall) (window_tube _ _ _).bounded
      (tube_mono hu le_rfl _) (sdiff_subset.trans (tube_mono le_rfl hv _)) ?_
    rintro t ⟨ht,hn⟩
    rw [← tube_union hu le_rfl hv] at ht
    rcases ht with ht | ht
    · by_cases h : t ∈ closedBall (y:ℂ) R
      · exact .inl (hd (mem_ball.mpr ((mem_closedBall.mp h).lt_of_ne
          (fun h' => hn (mem_sphere.mpr h')))))
      · exact .inr ⟨ht,h⟩
    · exact .inl ht

theorem earlier_mark (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R)
    (h : 2*R*e < m^2) (hx : x ≤ y) (hy : y + L ≤ z) :
    atX y (centered R L m d e) ⊆ leftAt R z (z-x) := by
  rw [leftAt,sub_sub_cancel,sdiff_eq]
  refine subset_inter ((centered_tube hm hd he).trans (tube_mono hx hy _)) ?_
  intro t ht hc
  have ho := atX_open y (centered_open R L m d e)
  rw [← closure_ball (z:ℂ) hR.ne'] at hc
  obtain ⟨u,hu,hb⟩ := mem_closure_iff.mp hc _ ho ht
  exact disjoint_left.mp (centered_disk hm hd hR h (.inl hy)) hu hb

variable [TopologicalSpace.SeparableSpace H]

theorem centered_merges (v : Vacuum Ω) (hp : PlanarLocal M) (hs : CircleCover M R)
    (hu : PlanarRigid Ω M)
    (hc : ∀ U : Set ℂ, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (hb : ContactBound Ω M R g) (hg : 0 ≤ g) (hL : 0 < L)
    (hm : 0 < m) (hd : m ≤ d) (he : e < R) (hR : 0 < R) (h : 2*R*e < m^2)
    (hf : ∀ j, Factor (F j))
    (hi : ∀ j : ℕ, F j ≤ M (atX (x+j*L) (centered R L m d e))) :
    Merges Ω (fun n : ℕ => M (tube R x (x+n*L)))
      (fun j : ℕ => M (tube R (x+j*L) (x+j*L+L))) F (L*g) := by
  have hn := hp.straight v.unit hu hs
  refine ⟨by simp,mul_nonneg hL.le hg,hf,?_⟩
  intro n hn'
  let y := x + n*L
  have hy : x < y := lt_add_of_pos_right _ (mul_pos (by exact_mod_cast hn') hL)
  have hz : y < y+L := lt_add_of_pos_right _ hL
  obtain ⟨h₁,h₂,h₃⟩ := tube_split hp.isotone hs hy.le hz.le
  rw [add_sub_cancel_left] at h₂
  rw [h₂] at h₃
  have ht := hp.spatial_test hs hc (isOpen_rightAt R y L) (window_rightAt _ _ _).bounded
  refine ⟨M (diskAt R y),M (leftAt R y (y-x)),M (rightAt R y L),
    h₁,h₂,?_,?_,(hi n).trans (hp.isotone (centered_rightArm hm hd he hR h)),
    hp.locality (disjoint_left_disk _ _ _).symm,hp.locality (disjoint_disk_right _ _ _),
    hp.locality (disjoint_left_right R y (sub_nonneg.mpr hy.le) hL.le),ht,?_⟩
  · rw [show x + ↑(n+1)*L = y + L by unfold y; rw [Nat.cast_succ]; ring]
    exact h₃
  · intro j hj
    refine (hi j).trans (hp.isotone (earlier_mark hm hd he hR h
      (le_add_of_nonneg_right (by positivity)) ?_))
    have ha : (j:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_iff.mpr hj)
    unfold y
    linarith only [mul_le_mul_of_nonneg_right ha hL.le]
  · change cutContact Ω M R y (y-x) L ≤ _
    rw [hn.translate _ _ _ (sub_pos.mpr hy) hL]
    exact (hb _ _ (sub_pos.mpr hy) hL).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (min_le_right _ _) hg))

end UniqueCFT.Entropy.Isolated
end
