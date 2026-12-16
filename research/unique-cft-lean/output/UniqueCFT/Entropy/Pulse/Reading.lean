module

public import UniqueCFT.Entropy.Pulse.Cuts
public import UniqueCFT.Entropy.Pulse.Placement
public import UniqueCFT.Entropy.Pulse.Transport

/-!
# The two cut costs in a common frame

The left cut is read in the initial disk frame. The right cut is
transported from the terminal disk to that same frame. A final vacuum
motion puts the segment at its actual location in the whole path.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {L R : Path → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {u : Path → Motion H}

/-- Both terms of the exterior loss are actual conditional information
readings on the same three consecutive pieces. -/
theorem Cuts.external_eq (c : Cuts Ω L D R u) (v : Vacuum Ω) (p q r : Path) :
    (spatialGain Ω).info (L p) D (R q) + (spatialGain Ω).info (L (p++q)) D (R r) =
      external Ω (L p) D (conjugate (u q) D) (conjugate (u q) (R r)) (join D (R q)) := by
  have he := spatial_info_conjugate (u q) v.unit (L (p++q)) D (R r)
  rw [c.fixes, c.left_join] at he
  rw [← he, v.symmetric (c.test_left p) (c.test_right q) (c.ld p) (c.lr p q) (c.dr q)]
  simp only [Gain.info, spatialGain, external, ← join_assoc,
    ← conjugate_join, ← c.tube]

theorem external_fixed (m : Motion H) (hΩ : ‖Ω‖ = 1) (he : m Ω = Ω)
    (A B C D E : VonNeumannAlgebra H) :
    external Ω (conjugate m A) (conjugate m B) (conjugate m C)
      (conjugate m D) (conjugate m E) = external Ω A B C D E := by
  rw [external, ← conjugate_join, chargeAt_fixed m hΩ he, chargeAt_fixed m hΩ he]
  rfl

variable {ι : Type*} [Preorder ι] {s : RailFamily Ω ι} (a : Placement s)

/-- The initial and final disk in one placement, and the exact tube
formed by adjoining its swept part to the initial disk. -/
structure Located (L : Path → VonNeumannAlgebra H) (D : VonNeumannAlgebra H)
    (R : Path → VonNeumannAlgebra H) (u : Path → Motion H)
    (p q r : Path) (i : ι) (m : Motion H) : Prop where
  fixes : m Ω = Ω
  left : a.left = conjugate m (L p)
  start : a.start = conjugate m D
  finish : a.finish = conjugate m (conjugate (u q) D)
  right : a.right = conjugate m (conjugate (u q) (R r))
  tube : a.segment i = conjugate m (join D (R q))

namespace Located

variable {a} {p q r : Path} {i : ι} {m : Motion H}

theorem loss (h : Located a L D R u p q r i m) (c : Cuts Ω L D R u) (v : Vacuum Ω) :
    a.loss i = (spatialGain Ω).info (L p) D (R q) +
      (spatialGain Ω).info (L (p++q)) D (R r) := by
  rw [Placement.loss, h.left, h.start, h.finish, h.right, h.tube,
    external_fixed _ v.unit h.fixes, c.external_eq v]

theorem reading (h : Located a L D R u p q r i m) (c : Cuts Ω L D R u) (v : Vacuum Ω)
    (flat : ι) {I : Path → ℝ} (hi : I (p++q++r) = s.signed flat i)
    (hf : ∀ l r, (spatialGain Ω).info (L l) D (R r) ≠ ⊤) :
    a.loss i ≠ ⊤ ∧ a.reading flat i = Path.placement
      (fun l r => ((spatialGain Ω).info (L l) D (R r)).toReal) I p q r := by
  rw [Placement.reading, h.loss c v, ENNReal.toReal_add (hf _ _) (hf _ _),
    Path.placement, hi]
  exact ⟨ENNReal.add_ne_top.mpr ⟨hf _ _,hf _ _⟩, rfl⟩

end Located
end UniqueCFT.Entropy.Pulse
end
