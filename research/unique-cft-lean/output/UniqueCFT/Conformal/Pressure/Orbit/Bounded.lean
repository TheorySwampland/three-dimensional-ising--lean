module

public import UniqueCFT.Conformal.Pressure.Orbit.Shared
public import UniqueCFT.Entropy.WordClipApprox

/-!
# Approximating a bounded commutant vector in both vacuum orbits

The commutant representatives stay bounded independently of the
approximation index. On the original side only existence of a bounded
representative at each index is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {Z : H →L[ℂ] H}

theorem bounded_common_orbit (hM : Cyclic M Ω) (hM' : Cyclic M.commutant Ω)
    (hΩ : ‖Ω‖ = 1) (hZ : Z ∈ M.commutant) :
    ∃ z : ℕ → H →L[ℂ] H, (∀ n, z n ∈ M.commutant) ∧ (∀ n, ‖z n‖ ≤ 4*‖Z‖+1) ∧
      (∀ n, ∃ y ∈ M, y Ω = z n Ω) ∧ Tendsto (fun n => z n Ω) atTop (𝓝 (Z Ω)) := by
  have hM'' : Cyclic M.commutant.commutant Ω := by
    rwa [VonNeumannAlgebra.commutant_commutant]
  obtain ⟨z,hz,hb,ht⟩ := PulseWord.Algebra.Double.bounded_orbit
    (D := sharedAlgebra M.commutant Ω) hΩ (fun _ ha => shared_generates hM' hM'' ha) hZ
  refine ⟨z, fun n => (hz n).1.1, hb, fun n => ?_, ht⟩
  obtain ⟨y,hy,he⟩ := (hz n).1.2
  rw [VonNeumannAlgebra.commutant_commutant] at hy
  exact ⟨y,hy,he⟩

end UniqueCFT.Entropy.Pressure
end
