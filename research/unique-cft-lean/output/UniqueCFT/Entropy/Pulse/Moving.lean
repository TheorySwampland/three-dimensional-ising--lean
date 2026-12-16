module

public import UniqueCFT.Geometry.Pulse.Separate
public import UniqueCFT.Geometry.Wedge.Net
public import UniqueCFT.Entropy.WordPhysical

/-! Measured arms in the rest frame of their common disk. Locality
supplies the separation of the three actual algebras, and the table
supplies finiteness before taking real parts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Net H) (Ω : H) {R L h τ k C : ℝ} {F : ℝ → ℝ → ℝ}

/-- Extended conditional information of the two arms at a fixed disk. -/
def info (R L : ℝ) (b c : ℝ → ℝ) : ℝ≥0∞ :=
  (spatialGain Ω).cut.info (N.alg (arm R L false b c)) (N.alg (disk R))
    (N.alg (arm R L true b c))

theorem separate (hl : Local N.alg) (R L : ℝ) (b c : ℝ → ℝ) :
    Apart (join (N.alg (disk R)) (N.alg (arm R L false b c)))
      (N.alg (arm R L true b c)) := by
  apply Apart.join_left
  · exact hl _ _ (isOpen_arm _ _ _ _ _) (isOpen_disk _)
      (fun _ hp _ hy => spacelike_disk hp hy)
  · exact hl _ _ (isOpen_arm _ _ _ _ _) (isOpen_arm _ _ _ _ _)
      (fun _ hp _ hy => spacelike_arms hp hy)

variable {N Ω}

/-- The disk algebra itself is unchanged by refinement. -/
def contact (hl : Local N.alg) {b c : ℝ → ℝ} (hf : info N Ω R L b c ≠ ⊤) :
    Contact Ω (N.alg (disk R)) where
  left := N.alg (arm R L false b c)
  right := N.alg (arm R L true b c)
  separate := separate N hl R L b c
  finite := hf

/-- A run is read from the table after returning its central disk to rest.
Both halves have the same pulse sign. -/
def ReadsRun (T : Path.Table Ω F h C) (N : Net H) (R τ k : ℝ) (m : ℕ) (i : Bool) : Prop :=
  let w := List.replicate m (Stroke.pulse i)
  let v := if i then k else -k
  T.full w w = info N Ω R (m*h) (bend h τ v) (drift h τ v)

namespace ReadsRun

variable {T : Path.Table Ω F h C} {m : ℕ}

theorem finite (hr : ReadsRun T N R τ k m true) (v : Vacuum Ω) :
    info N Ω R (m*h) (bend h τ k) (drift h τ k) ≠ ⊤ := by
  have he : T.full (List.replicate m (.pulse true)) (List.replicate m (.pulse true)) =
      info N Ω R (m*h) (bend h τ k) (drift h τ k) := hr
  exact he ▸ T.finite v _ _

def moving (hr : ReadsRun T N R τ k m true) (v : Vacuum Ω) (hl : Local N.alg) :
    Contact Ω (N.alg (disk R)) := contact hl (hr.finite v)

theorem measured (hr : ReadsRun T N R τ k m true) (v : Vacuum Ω) (hl : Local N.alg) :
    (hr.moving v hl).amount = Path.arm T.loss true m :=
  congrArg ENNReal.toReal (show T.full (List.replicate m (.pulse true))
    (List.replicate m (.pulse true)) = info N Ω R (m*h) (bend h τ k) (drift h τ k)
    from hr).symm

end ReadsRun
end UniqueCFT.Entropy.Pulse
end
