module

public import UniqueCFT.Entropy.Planar.Representation
public import UniqueCFT.Entropy.WordModular

/-! Interior matrix approximation on a plane in a different inertial
frame, including a reflection of time orientation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse Sweep PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} (h : PlanarLocal (planeNet N)) {f : Point → Point} {A : Set ℂ}

include h

theorem approximable_develop (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    Approximable (N.alg (develop A)) := by
  rw [← planeNet_open N ho]
  exact h.matrix A ho hb

theorem approximable_frame (u : Motion H)
    (hu : ∀ U, IsOpen U → conjugate u (N.alg U) = N.alg (f '' U))
    (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    Approximable (N.alg (f '' develop A)) := by
  rw [← hu _ (isOpen_develop ho)]
  exact Planar.represent_approximable u (approximable_develop h ho hb)

theorem approximable_reflected_frame (J : Conjugation H)
    (hj : ∀ U, IsOpen U → J.image (N.alg U) = N.alg (f '' U))
    (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    Approximable (N.alg (f '' develop A)) := by
  rw [← hj _ (isOpen_develop ho)]
  exact J.approximable (approximable_develop h ho hb)

end UniqueCFT.Entropy.Pulse
end
