module

public import UniqueCFT.Entropy.Pulse.FrameMotion

/-! All three pieces of a replacement occupy one frame. The outer
measurement is the commutant of the complete tube, regardless of
which segment was marked. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R h τ k : ℝ}

def placed (N : Net H) (R h τ k : ℝ) (l : Path) (U : Set Point) : VonNeumannAlgebra H :=
  N.alg (railFrame R '' (transport h τ k l '' U))

def segment (N : Net H) (R h τ k : ℝ) (l p : Path) : VonNeumannAlgebra H :=
  join (placed N R h τ k l (disk R)) (placed N R h τ k l (pathArm R h τ k true p))

def wholeTube (N : Net H) (R h τ k : ℝ) (w : Path) : VonNeumannAlgebra H :=
  join (N.alg (railFrame R '' disk R)) (N.alg (railFrame R '' pathArm R h τ k true w))

namespace RailMotion

variable (V : RailMotion N Ω R) (u : Frames N Ω h τ k)

theorem placed_eq (l : Path) {U : Set Point} (ho : IsOpen U) :
    placed N R h τ k l U = conjugate (V.op * u.op l) (N.alg U) := by
  rw [conjugate_mul, u.image _ _ ho, V.image _ (transport_open _ _ _ _ ho)]
  rfl

theorem placed_move_eq (l p : Path) {U : Set Point} (ho : IsOpen U) :
    placed N R h τ k l (transport h τ k p '' U) =
      conjugate (V.op * u.op l) (conjugate (u.op p) (N.alg U)) := by
  rw [u.image _ _ ho, V.placed_eq u l (transport_open _ _ _ _ ho)]

theorem segment_eq (l p : Path) :
    segment N R h τ k l p = conjugate (V.op * u.op l)
      (join (N.alg (disk R)) (N.alg (pathArm R h τ k true p))) := by
  rw [segment, V.placed_eq u _ (isOpen_disk _), V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
    conjugate_join]

theorem whole_eq (w : Path) : wholeTube N R h τ k w =
    conjugate V.op (join (N.alg (disk R)) (N.alg (pathArm R h τ k true w))) := by
  rw [conjugate_join, V.image _ (isOpen_disk _), V.image _ (isOpen_pathArm _ _ _ _ _ _)]
  rfl

include V u

theorem finish_le (hg : Gluing N R h τ k) (l p : Path) :
    placed N R h τ k l (transport h τ k p '' disk R) ≤ segment N R h τ k l p := by
  rw [V.segment_eq u, V.placed_move_eq u _ _ (isOpen_disk _), hg.tube,
    u.image _ _ (isOpen_disk _)]
  exact conjugate_mono _ (le_join_left _ _)

theorem segment_join (hg : Gluing N R h τ k) (l p r : Path) :
    join (segment N R h τ k l p)
      (join (placed N R h τ k l (pathArm R h τ k false l))
        (placed N R h τ k l (transport h τ k p '' pathArm R h τ k true r))) =
      wholeTube N R h τ k (l ++ p ++ r) := by
  rw [V.segment_eq u, V.placed_eq u _ (isOpen_pathArm _ _ _ _ _ _),
    V.placed_move_eq u _ _ (isOpen_pathArm _ _ _ _ _ _), ← conjugate_join,
    ← conjugate_join, conjugate_mul, V.whole_eq]
  have hu (w q : Path) : N.alg (pathArm R h τ k true (w ++ q)) =
      join (N.alg (pathArm R h τ k true w))
        (conjugate (u.op w) (N.alg (pathArm R h τ k true q))) := by
    rw [hg.right, u.image _ _ (isOpen_pathArm _ _ _ _ _ _)]
  have hd : join (N.alg (disk R)) (N.alg (pathArm R h τ k true l)) =
      conjugate (u.op l) (join (N.alg (disk R)) (N.alg (pathArm R h τ k false l))) := by
    rw [hg.tube, conjugate_join, u.image _ _ (isOpen_disk _), u.image _ _ (isOpen_pathArm _ _ _ _ _ _)]
  rw [List.append_assoc, hu, ← join_assoc (N.alg (disk R)) (N.alg (pathArm R h τ k true l)),
    hd, ← conjugate_join (u.op l), hu p r]
  rw [join_assoc, join_assoc, ← join_assoc (N.alg (pathArm R h τ k true p)),
    join_comm (N.alg (pathArm R h τ k true p)) (N.alg (pathArm R h τ k false l)),
    join_assoc]

theorem segment_cap (hg : Gluing N R h τ k) (l p r : Path) :
    Algebra.cap (segment N R h τ k l p)
      (join (placed N R h τ k l (pathArm R h τ k false l))
        (placed N R h τ k l (transport h τ k p '' pathArm R h τ k true r))) =
      (wholeTube N R h τ k (l ++ p ++ r)).commutant := by
  rw [Algebra.cap, V.segment_join u hg]

end RailMotion
end UniqueCFT.Entropy.Pulse
end
