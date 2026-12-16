module

public import UniqueCFT.Entropy.Pulse.Develop
public import UniqueCFT.Entropy.Pulse.Moving
public import UniqueCFT.Entropy.Contact.Seam

/-!
The time-zero net obtained from a spacetime net by taking the domains
of dependence of open windows. Its straight cuts agree with the
conditional information of the two static arms and the central disk.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Sweep Metric Set

open PulseWord PulseWord.Algebra
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Net H) (Ω : H)

/-- Open windows generate the planar reading. Interior is used for
arbitrary subsets, as the spacetime locality axiom concerns open sets. -/
def planeNet (A : Set ℂ) : VonNeumannAlgebra H := N.alg (develop (interior A))

theorem planeNet_open {A : Set ℂ} (hA : IsOpen A) : planeNet N A = N.alg (develop A) := by
  rw [planeNet, hA.interior_eq]

theorem planeNet_monotone : Monotone (planeNet N) :=
  fun _ _ h => N.mono (develop_mono (interior_mono h))

theorem planeNet_local (hl : Local N.alg) {A B : Set ℂ} (hd : Disjoint A B) :
    Apart (planeNet N A) (planeNet N B) := by
  apply hl _ _ (isOpen_develop isOpen_interior) (isOpen_develop isOpen_interior)
  exact fun _ hp _ hq => spacelike_develop (hd.symm.mono interior_subset interior_subset) hp hq

theorem planarLocal (hl : Local N.alg)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U)) :
    PlanarLocal (planeNet N) where
  isotone := planeNet_monotone N
  locality := planeNet_local N hl
  matrix A hA hB := by
    rw [planeNet_open N hA]
    exact hm _ (isOpen_develop hA) (bounded_develop hB)

theorem planeNet_disk (R : ℝ) : planeNet N (ball 0 R) = N.alg (disk R) := by
  rw [planeNet_open _ isOpen_ball, develop_ball]

theorem planeNet_left (R L : ℝ) : planeNet N (leftArm R L) = N.alg (arm R L false 0 0) := by
  rw [planeNet_open _ (by rw [← leftAt_zero]; exact isOpen_leftAt _ _ _), develop_leftArm]

theorem planeNet_right (R L : ℝ) : planeNet N (rightArm R L) = N.alg (arm R L true 0 0) := by
  rw [planeNet_open _ (by rw [← rightAt_zero]; exact isOpen_rightAt _ _ _), develop_rightArm]

theorem cutContact_at (R x u v : ℝ) :
    cutContact Ω (planeNet N) R x u v =
      (spatialGain Ω).cut.info (N.alg (move x 0 0 '' arm R u false 0 0))
        (N.alg (move x 0 0 '' disk R)) (N.alg (move x 0 0 '' arm R v true 0 0)) := by
  rw [cutContact, planeNet_open _ (show IsOpen (diskAt R x) from isOpen_ball),
    planeNet_open _ (isOpen_leftAt _ _ _), planeNet_open _ (isOpen_rightAt _ _ _),
    develop_diskAt, develop_leftAt, develop_rightAt]
  rfl

theorem cutContact_zero (R u v : ℝ) :
    cutContact Ω (planeNet N) R 0 u v =
      (spatialGain Ω).cut.info (N.alg (arm R u false 0 0))
        (N.alg (disk R)) (N.alg (arm R v true 0 0)) := by
  rw [cutContact, diskAt_zero, leftAt_zero, rightAt_zero, planeNet_disk, planeNet_left, planeNet_right]
  rfl

theorem cutContact_info (R L : ℝ) :
    cutContact Ω (planeNet N) R 0 L L = info N Ω R L 0 0 :=
  cutContact_zero N Ω R L L

/-- The real-valued straight entry required by the pulse table. Empty
right words are handled by the cut identity itself. -/
theorem straight_of_flat {R h : ℝ} (hh : 0 < h) {d : Path → Path → ℝ≥0∞}
    (hd : (spatialGain Ω).cut.Realizes d)
    (hread : ∀ m : ℕ, 0 < m → d [.flat] (Path.flats m) =
      (spatialGain Ω).cut.info (N.alg (arm R (4 * h) false 0 0))
        (N.alg (disk R)) (N.alg (arm R (4 * m * h) true 0 0))) (m : ℕ) :
    (d [.flat] (Path.flats m)).toReal =
      netContact Ω (planeNet N) R (4 * h) (4 * m * h) := by
  rcases m.eq_zero_or_pos with hm | hm
  · subst m
    simp [netContact, Path.flats, hd.nil_right]
  rw [netContact_eq _ _ _ (by positivity : 0 < 4 * h)
    (by positivity : 0 < 4 * (m : ℝ) * h), cutContact_zero, hread m hm]


end UniqueCFT.Entropy.Pulse
end
