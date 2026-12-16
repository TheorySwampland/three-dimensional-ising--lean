module

public import UniqueCFT.Entropy.WordPath
import Mathlib.Tactic.Ring

/-! Reversal preserves horizontal endpoints. A word with an arbitrary
endpoint can be continued to a horizontal endpoint by three copies
with the two middle signs changed. -/

@[expose] public section
namespace UniqueCFT.Entropy.PulseWord.Path

private def turned (p : Frame) : Frame :=
  ⟨p.length, p.charge, 2 * p.charge * p.length - p.area⟩

private theorem turned_join (p q : Frame) : turned (join p q) = join (turned q) (turned p) := by
  simp only [turned, join, Nat.cast_add, Frame.mk.injEq]
  exact ⟨Nat.add_comm _ _, add_comm _ _, by ring⟩

private theorem turned_step (i : Stroke) : turned (step i) = step i := by
  cases i <;> simp [turned, step, horizontal]; ring

private theorem endpoint_reverse (w : Path) : endpoint w.reverse = turned (endpoint w) := by
  induction w with
  | nil => simp [turned, endpoint, horizontal]
  | cons i w ih =>
    rw [List.reverse_cons, endpoint_append, ih]
    change _ = turned (join (step i) (endpoint w))
    rw [turned_join, turned_step]
    simp [endpoint, join, horizontal]

theorem Straight.reverse {w : Path} (hw : Straight w) : Straight w.reverse := by
  obtain ⟨n,hn⟩ := hw
  exact ⟨n, by rw [endpoint_reverse, hn]; simp [turned, horizontal]⟩

def oppositeStroke : Stroke → Stroke
  | .pulse i => .pulse (!i)
  | .flat => .flat

def oppositePath (w : Path) : Path := w.map oppositeStroke

private def oppositeFrame (p : Frame) : Frame := ⟨p.length, -p.charge, -p.area⟩

private theorem opposite_join (p q : Frame) :
    oppositeFrame (join p q) = join (oppositeFrame p) (oppositeFrame q) := by
  simp only [oppositeFrame, join, Frame.mk.injEq]
  exact ⟨trivial, by ring, by ring⟩

private theorem opposite_step (i : Stroke) : step (oppositeStroke i) = oppositeFrame (step i) := by
  cases i with
  | flat => decide
  | pulse b => cases b <;> decide

private theorem endpoint_opposite (w : Path) : endpoint (oppositePath w) = oppositeFrame (endpoint w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change join (step (oppositeStroke i)) (endpoint (oppositePath w)) = _
    rw [opposite_step, ih, endpoint, opposite_join]

/-- A horizontal completion containing the given word as both
its prefix and its suffix. -/
def balancedPath (w : Path) : Path := w ++ (oppositePath w ++ oppositePath w ++ w)

theorem endpoint_balancedPath (w : Path) :
    endpoint (balancedPath w) = horizontal (4 * (endpoint w).length) := by
  simp only [balancedPath, endpoint_append, endpoint_opposite, oppositeFrame, join, horizontal,
    Nat.cast_add, Frame.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem exists_straight_extension (w : Path) : ∃ v : Path, Straight (w ++ v) :=
  ⟨_, _, endpoint_balancedPath w⟩

end UniqueCFT.Entropy.PulseWord.Path
