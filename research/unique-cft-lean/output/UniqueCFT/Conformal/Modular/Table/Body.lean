module

public import UniqueCFT.Conformal.Modular.Table.Long
public import UniqueCFT.Entropy.Pulse.Segment
import Mathlib.Tactic.Ring

/-! At a cut of the first run, the algebra of the measured open body
has an exact description by the initial disk and the forward arm.
Adding the intermediate open disks costs nothing by gluing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Geometry.Pulse Geometry.Wedge Geometry.RayCut Entropy.Pulse Entropy.PulseWord
open Entropy.PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {S : System H} {R h τ k : ℝ} {j m : ℕ} (s : Speed R h τ k)

include s in
theorem transport_first (m : ℕ) : transport h τ k (first m) = stepMove h τ k m := by
  have he := trajectory_end k (first m) s.step s.shoulder s.short
  have hx := trajectory_run k m true s.step s.shoulder s.short
    (a := m*h) ⟨mul_nonneg (Nat.cast_nonneg _) s.step.le, le_rfl⟩
  simp only [strength, ↓reduceIte, bend_end _ _ s.step s.shoulder s.short,
    drift_end _ _ s.step s.shoulder s.short] at hx
  rw [first, duration_run] at he
  rw [transport, first, duration_run, ← he.1, ← he.2, hx.1, hx.2, stepMove, Int.cast_natCast]

include s in
theorem first_disk_le (hg : Gluing N R h τ k) (hj : j ≤ m) :
    N.alg (stepMove h τ k j '' disk R) ≤
      join (N.alg (disk R)) (N.alg (pathArm R h τ k true (first m))) := by
  have he : first m = first j ++ first (m-j) := by
    rw [first, first, first, ← List.replicate_add, Nat.add_sub_of_le hj]
  rw [← transport_first s, he, hg.right]
  refine le_trans ?_ (join_mono le_rfl (le_join_left _ _))
  rw [hg.tube]
  exact le_join_left _ _

include s in
theorem runBody_eq (hg : Gluing N R h τ k) (m : ℕ) :
    N.alg (runBody R h τ k m) =
      join (N.alg (disk R)) (N.alg (pathArm R h τ k true (first m))) := by
  have ha : pathArm R h τ k true (first m) = pulseArm R (m*h) h τ k true :=
    pathArm_run R k true true m s.step s.shoulder s.short
  refine le_antisymm (N.generate _ _ (runBody_open _ _ _ _ _) ?_) (join_le.mpr ⟨?_, ?_⟩)
  · intro p hp
    rcases hp with hp | hp
    · rw [ha]
      exact ⟨_, isOpen_arm _ _ _ _ _, hp, le_join_right _ _⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      obtain ⟨hj,hp⟩ := mem_iUnion.mp hj
      exact ⟨_, stepMove_open _ _ _ _ (isOpen_disk _), hp, first_disk_le s hg hj⟩
  · refine N.mono fun p hp => runBody_disk (Nat.zero_le _) ?_
    exact ⟨p,hp,by simp⟩
  · rw [ha]
    exact N.mono subset_union_left

/-- A discrete marked frame is exactly a Weyl motion, with no residual
central translation. -/
def centerOp (S : System H) (R h τ k : ℝ) (i : ℕ) : Motion H :=
  S.weyl.op (-(mark R h τ k i)) (-(tilt h τ k i))

theorem center_fixes (S : System H) (R h τ k : ℝ) (i : ℕ) :
    centerOp S R h τ k i S.modular.vacuum = S.modular.vacuum := S.vacuum_weyl _ _

theorem center_image (R h τ k : ℝ) (i : ℕ) (p : Point) :
    weylMove (-(mark R h τ k i)) (-(tilt h τ k i)) (railFrame R p) =
      railFrame R (stepMove h τ k (-(i:ℤ)) p) := by
  rw [stepMove, railFrame_move, weylMove, mark, tilt, Int.cast_neg, Int.cast_natCast]
  congr 1 <;> ring

theorem center_body (S : System H) (R h τ k : ℝ) (m i : ℕ) :
    conjugate (centerOp S R h τ k i) (S.net.alg (railFrame R '' runBody R h τ k m)) =
      S.net.alg (runDomain R h τ k m i) := by
  rw [centerOp, S.weyl_image _ _ _ (isOpen_railFrame _ (runBody_open _ _ _ _ _)),
    runDomain, image_image, image_image]
  simp only [center_image]

include s in
theorem center_first (hg : Gluing S.net R h τ k)
    (V : RailMotion S.net S.modular.vacuum R) (m i : ℕ) :
    conjugate (centerOp S R h τ k i) (wholeTube S.net R h τ k (first m)) =
      S.net.alg (runDomain R h τ k m i) := by
  rw [← center_body, ← V.image _ (runBody_open _ _ _ _ _), runBody_eq s hg, V.whole_eq]

theorem center_cut (S : System H) {i : ℕ} (hi : i ≤ m) :
    conjugate (centerOp S R h τ k i) (S.net.cut (s.upperProfile (long m))).commutant =
      (S.net.cut (rest s (long m) (i*h))).commutant := by
  rw [centerOp, ← conjugate_commutant, rebase_algebra, rest_eq s hi]

theorem center_raised (S : System H) {i : ℕ} (hi : i ≤ m) (f : Profile) :
    conjugate (centerOp S R h τ k i)
        (S.net.cut (offsetProfile (mark R h τ k i) f + s.upperProfile (long m))).commutant =
      (S.net.cut (f + rest s (long m) (i*h))).commutant := by
  rw [centerOp, ← conjugate_commutant, rebase_algebra, rebase_add, rest_eq s hi]

end UniqueCFT.Modular.Table
end
