module

public import UniqueCFT.Entropy.Pulse.Guarded
public import UniqueCFT.Geometry.Pulse.RailLip

/-!
# Outward changes in the frame of a marked segment

Both heights use increasing exterior order. Thus the upper one is the
ordinary upper profile and the lower one is the negative of the ordinary
lower profile. A change has compact support strictly between the two
marked disks on each rail, in the coordinates of the initial disk.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Variation

open Geometry.Pulse Geometry.Pulse.Layer PulseWord

abbrev Shape := Bool → ℝ → ℝ

/-- Horizontal coordinate of the ending rim point on the selected rail. -/
def offset (R h τ k : ℝ) (w : Path) (i : Bool) : ℝ :=
  duration h w + orient i R * endBend h τ k w

/-- Add this to an unsigned height in the local frame to return to the
ambient rail coordinates after the word w. -/
def shear (R h τ k : ℝ) (w : Path) (i : Bool) (x : ℝ) : ℝ :=
  endDrift h τ k w + 2 * endBend h τ k w * x + orient i R * endBend h τ k w ^ 2

variable {R h τ k : ℝ} (s : Speed R h τ k)

def curve (w : Path) : Shape :=
  fun i => if i then s.upperProfile w else -s.lowerProfile w

@[simp] theorem curve_true (w : Path) : curve s w true = s.upperProfile w := rfl
@[simp] theorem curve_false (w : Path) : curve s w false = -s.lowerProfile w := rfl

structure Outward (p : Path) (f : Shape) : Prop where
  lip : ∀ i, Lip (f i)
  le : f ≤ curve s p
  near : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ x, x ≤ ε ∨ offset R h τ k p i - ε ≤ x →
    f i x = curve s p i x

/-- The unchanged exterior is measured in its original global frame.
Only the differences of the two local profiles have to be translated. -/
def displaced (l p r : Path) (f : Shape) : Shape :=
  fun i x => curve s (l++p++r) i x +
    (f i (x - offset R h τ k l i) - curve s p i (x - offset R h τ k l i))

structure Placed (l p r : Path) (f : Shape)
    (a : Rails (2*R) (duration h (l++p++r))) : Prop where
  upper : a.g = displaced s l p r f true
  lower : -a.k = displaced s l p r f false

end UniqueCFT.Entropy.Pulse.Variation
end
