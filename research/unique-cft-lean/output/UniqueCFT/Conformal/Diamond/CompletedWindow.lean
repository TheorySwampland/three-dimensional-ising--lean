module

public import UniqueCFT.Conformal.Diamond.Completed
public import UniqueCFT.Conformal.Spectrum.Center
import Mathlib.Tactic.Linarith

/-! The shifted diamonds used in the two cap readings. The smaller
plane measurement can be translated through the full averaging interval.
All algebras act on the vacuum space of the original reconstruction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Future

open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Metric
open GNS.Spectrum Entropy.Planar UniqueCFT.Modular.Bisognano
open UniqueCFT.Geometry.Wedge (conjugate)

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hR : IsWightmanReconstruction μ R) (D : Records μ)
    (hp : Completion.PlaneLocal (ground hμ hR).net
      (represent (Wick.orientedPlane hμ hR) ∘ D.openNet))
    {T a h : ℝ}

include hp

theorem shifted_ball (T r : ℝ) :
    completed hμ hR T (2*r) = conjugate (GNS.translationUnitary R ((T+r) • time))
      (Wick.planeReading hμ hR D (ball 0 r)) := by
  rw [← Wick.center_disk hμ hR D hp, completed_time, show -r+(T+r) = T by ring]

theorem shifted_inner (hh : 0 < h) (hlo : T < -4*h) (hhi : 4*h < T+a)
    (s : ℝ) (hs : |s| ≤ 1) (A : GNS.space R →L[ℂ] GNS.space R)
    (hA : A ∈ Wick.planeReading hμ hR D (ball 0 (3*h))) :
    ((GNS.timeGroup R time).U (h*s)).comp (A.comp ((GNS.timeGroup R time).U (-(h*s)))) ∈
      completed hμ hR T a := by
  rw [← Wick.center_disk hμ hR D hp] at hA
  have hs' := abs_le.mp (show |h*s| ≤ h by
    rw [abs_mul,abs_of_pos hh]
    exact mul_le_of_le_one_right hh.le hs)
  have hi : conjugate (GNS.translationUnitary R ((h*s) • time))
      (completed hμ hR (-(3*h)) (2*(3*h))) ≤ completed hμ hR T a := by
    rw [completed_time]
    exact completed_inclusion hμ hR (by linarith [hs'.1]) (by linarith [hs'.2])
  have hm := hi (Entropy.PulseWord.Algebra.conjugate_mem _ hA)
  change (GNS.translation R ((h*s) • time)).comp (A.comp (GNS.translation R ((-(h*s)) • time))) ∈ _
  rw [neg_smul]
  exact hm

theorem shifted_outer (hh : 0 < h) (hT : T = 40*h/2-40*h ∨ T = -(40*h)/2-40*h) :
    completed hμ hR T (2*(40*h)) ≤ Wick.planeReading hμ hR D (ball 0 (80*h)) := by
  rw [← Wick.center_disk hμ hR D hp]
  exact completed_inclusion hμ hR (by rcases hT with h | h <;> linarith)
    (by rcases hT with h | h <;> linarith)

theorem shifted_bounds (hh : 0 < h) (hT : T = 40*h/2-40*h ∨ T = -(40*h)/2-40*h) :
    (∀ s : ℝ, |s| ≤ 1 → ∀ A ∈ Wick.planeReading hμ hR D (ball 0 (3*h)),
      ((GNS.timeGroup R time).U (h*s)).comp (A.comp ((GNS.timeGroup R time).U (-(h*s)))) ∈
        completed hμ hR T (2*(40*h))) ∧
    completed hμ hR T (2*(40*h)) ≤ Wick.planeReading hμ hR D (ball 0 (80*h)) :=
  ⟨shifted_inner hμ hR D hp hh (by rcases hT with h | h <;> linarith)
    (by rcases hT with h | h <;> linarith), shifted_outer hμ hR D hp hh hT⟩

end UniqueCFT.Diamond.Future
end
