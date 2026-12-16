module

public import UniqueCFT.Entropy.Contact.Covariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Removal of one circular seam implies all three additivity statements
for the two-cut argument. The local hypothesis is formulated for disk
covers without any reference to tubes or information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open PulseWord.Algebra Metric Set
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {r u v w : ℝ}

/-- Disk covers of the complement of one circular seam generate the
whole algebra. Only points in the given bounded open region are tested. -/
def CircleCover (M : Set ℂ → VonNeumannAlgebra H) (r : ℝ) : Prop :=
  ∀ (A : Set ℂ), IsOpen A → Bornology.IsBounded A → ∀ (c : ℂ) (T : VonNeumannAlgebra H),
    (∀ z ∈ A \ sphere c r, ∃ d : ℝ, 0 < d ∧ ball z d ⊆ A ∧ M (ball z d) ≤ T) → M A ≤ T

/-- Hypotheses on the open regions of a spatial net. -/
structure PlanarLocal (M : Set ℂ → VonNeumannAlgebra H) : Prop where
  isotone : Monotone M
  locality : ∀ {A B}, Disjoint A B → Apart (M A) (M B)
  matrix : ∀ A, IsOpen A → Bornology.IsBounded A → Approximable (M A)

theorem CircleCover.glue (hs : CircleCover M r) (hm : Monotone M)
    {A B D : Set ℂ} {c : ℂ}
    (ha : IsOpen A) (hb : IsOpen B) (hd : IsOpen D) (ht : Bornology.IsBounded A)
    (h₁ : B ⊆ A) (h₂ : D ⊆ A) (h₃ : A \ sphere c r ⊆ B ∪ D) :
    M A = join (M B) (M D) := by
  refine le_antisymm (hs A ha ht c _ ?_) (join_le.mpr ⟨hm h₁,hm h₂⟩)
  intro z hz
  rcases h₃ hz with hz | hz
  · obtain ⟨d,hp,he⟩ := Metric.isOpen_iff.mp hb z hz
    exact ⟨d,hp,he.trans h₁,(hm he).trans (le_join_left _ _)⟩
  · obtain ⟨d,hp,he⟩ := Metric.isOpen_iff.mp hd z hz
    exact ⟨d,hp,he.trans h₂,(hm he).trans (le_join_right _ _)⟩

theorem mem_leftAt_neg {x a : ℝ} {z : ℂ} :
    z ∈ leftAt r x a ↔ -z ∈ rightAt r (-x) a := by
  rw [leftAt,rightAt,mem_sdiff,mem_sdiff]
  simp only [mem_tube,Complex.neg_im,abs_neg,Complex.neg_re,mem_closedBall,dist_eq_norm,
    Complex.ofReal_neg,neg_sub_neg,norm_sub_rev,show chord r (-z.im) = chord r z.im by
      rw [chord,chord,neg_sq]]
  have h₁ : x-a-chord r z.im < z.re ↔ -z.re < -x+a+chord r z.im := by
    constructor <;> intro <;> linarith
  have h₂ : z.re < x+chord r z.im ↔ -x-chord r z.im < -z.re := by
    constructor <;> intro <;> linarith
  rw [h₁,h₂]
  tauto

theorem leftAt_shift_subset (r u : ℝ) (hv : 0 ≤ v) :
    leftAt r 0 u ⊆ leftAt r v (u+v) := by
  intro z hz
  rw [mem_leftAt_neg,neg_zero] at hz
  rw [mem_leftAt_neg]
  have ht := rightAt_shift_subset r (-v) u hv
  rw [neg_add_cancel,add_comm v u] at ht
  exact ht hz

private theorem ball_of_closed_off_seam {c z : ℂ} (hc : z ∈ closedBall c r)
    (hn : z ∉ sphere c r) : z ∈ ball c r :=
  mem_ball.mpr ((mem_closedBall.mp hc).lt_of_ne fun h => hn (mem_sphere.mpr h))

namespace CircleCover

theorem right (hs : CircleCover M r) (hm : Monotone M) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    M (rightAt r 0 (v+w)) = join (M (rightAt r 0 v)) (M (rightAt r v w)) := by
  apply hs.glue hm (c := (v : ℂ)) (isOpen_rightAt _ _ _) (isOpen_rightAt _ _ _)
    (isOpen_rightAt _ _ _) (window_rightAt _ _ _).bounded
  · rw [rightAt_zero,rightAt_zero]
    exact rightArm_mono r (le_add_of_nonneg_right hw)
  · simpa only [zero_add] using rightAt_shift_subset r 0 w hv
  · rw [rightAt,rightAt,zero_add,zero_add]
    rintro z ⟨⟨ht,hd⟩,hn⟩
    rw [← tube_union hv le_rfl (le_add_of_nonneg_right hw)] at ht
    rcases ht with ht | ht
    · exact Or.inl ⟨ht,hd⟩
    · by_cases h : z ∈ closedBall (v : ℂ) r
      · have h' := ball_of_closed_off_seam h hn
        rw [← tube_singleton] at h'
        exact Or.inl ⟨tube_mono hv le_rfl _ h',hd⟩
      · exact Or.inr ⟨ht,h⟩

theorem left (hs : CircleCover M r) (hm : Monotone M) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    M (leftAt r v (u+v)) = join (M (leftAt r v v)) (M (leftAt r 0 u)) := by
  apply hs.glue hm (c := (0 : ℂ)) (isOpen_leftAt _ _ _) (isOpen_leftAt _ _ _)
    (isOpen_leftAt _ _ _) (window_leftAt _ _ _).bounded
  · exact sdiff_subset_sdiff (tube_mono (by linarith) le_rfl _) Subset.rfl
  · exact leftAt_shift_subset r u hv
  · rw [leftAt,leftAt,leftAt,sub_self,zero_sub,Complex.ofReal_zero,
      show v-(u+v) = -u by ring]
    rintro z ⟨⟨ht,hd⟩,hn⟩
    rw [← tube_union (neg_nonpos.mpr hu) le_rfl hv] at ht
    rcases ht with ht | ht
    · by_cases h : z ∈ closedBall 0 r
      · have h' := ball_of_closed_off_seam h hn
        rw [← Complex.ofReal_zero,← tube_singleton] at h'
        exact Or.inl ⟨tube_mono le_rfl hv _ h',hd⟩
      · exact Or.inr ⟨ht,h⟩
    · exact Or.inl ⟨ht,hd⟩

theorem disk (hs : CircleCover M r) (hm : Monotone M)
    {A : Set ℂ} {c : ℂ} (ha : IsOpen A) (ht : Bornology.IsBounded A)
    (hd : ball c r ⊆ A) :
    M A = join (M (ball c r)) (M (A \ closedBall c r)) := by
  apply hs.glue hm (c := c) ha isOpen_ball (ha.sdiff isClosed_closedBall) ht hd sdiff_subset
  rintro z ⟨hz,hn⟩
  by_cases h : z ∈ closedBall c r
  · exact Or.inl (ball_of_closed_off_seam h hn)
  · exact Or.inr ⟨hz,h⟩

theorem tube (hs : CircleCover M r) (hm : Monotone M) (hv : 0 ≤ v) :
    join (M (diskAt r 0)) (M (rightAt r 0 v)) = join (M (diskAt r v)) (M (leftAt r v v)) := by
  rw [diskAt,diskAt,rightAt,leftAt,sub_self,zero_add]
  have ht (c : ℂ) := hs.disk hm (c := c) (isOpen_tube r 0 v) (window_tube r 0 v).bounded
  exact (ht (c := (↑(0 : ℝ) : ℂ)) (by rw [← tube_singleton]; exact tube_mono le_rfl hv _)).symm.trans
    (ht (c := (v : ℂ)) (by rw [← tube_singleton]; exact tube_mono hv le_rfl _))

end CircleCover

theorem PlanarLocal.straight (h : PlanarLocal M) (hΩ : ‖Ω‖ = 1)
    (he : PlanarRigid Ω M) (hs : CircleCover M r) : StraightNet Ω M r where
  isotone := h.isotone
  locality := h.locality
  disk x := h.matrix (diskAt r x) isOpen_ball isBounded_ball
  left _ _ _ := h.matrix _ (isOpen_leftAt _ _ _) (window_leftAt _ _ _).bounded
  right _ _ _ := h.matrix _ (isOpen_rightAt _ _ _) (window_rightAt _ _ _).bounded
  translate x u v _ _ := he.cut_translate hΩ _ x u v
  right_seam _ _ hv hw := hs.right h.isotone hv.le hw.le
  left_seam _ _ hu hv := hs.left h.isotone hu.le hv.le
  tube_seam _ hv := hs.tube h.isotone hv.le

end UniqueCFT.Entropy.Sweep
end
