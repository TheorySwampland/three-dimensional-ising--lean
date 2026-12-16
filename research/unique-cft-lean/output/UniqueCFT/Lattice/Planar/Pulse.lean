module

public import UniqueCFT.Lattice.Planar.Tests
public import UniqueCFT.Entropy.Pulse.Reversal.Gluing
public import UniqueCFT.Entropy.Pulse.FrameMotion
public import UniqueCFT.Entropy.Planar.Development

/-! The physical pulse cuts follow from the disk identification and
ordinary motions. Neither gluing nor interior matrix approximation is
an input, even on an accelerated arm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Records

open MeasureTheory Set Metric Coupling Geometry.Wedge Geometry.Pulse Pulse PulseWord
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    (D : Records μ) (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H) {S : Geometry.Wedge.System H}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      S.net.alg (develop (ball z r)) = represent e (D.net (ball z r)))
    {T : Translation H} (hT : T.Covariant S.net.alg)
    {R k h τ : ℝ} {Ω : H}

include hμ hd hT

theorem pulse_gluing (s : Speed R h τ k) (u : Frames S.net Ω h τ k) :
    Gluing S.net R h τ k :=
  s.gluing (D.propagates (ν := ν) hμ e hd hT) (D.plane_cover (ν := ν) hμ e hd R) u

variable [TopologicalSpace.SeparableSpace H]
    (hl : Local S.net.alg)
    (hc : ∀ U, IsOpen U → U.Nonempty → Algebra.Cyclic (S.net.alg U) Ω)

include hl hc

theorem pulse_cuts (s : Speed R h τ k) (u : Frames S.net Ω h τ k) :
    Cuts Ω (fun p => S.net.alg (pathArm R h τ k false p)) (S.net.alg (disk R))
      (fun q => S.net.alg (pathArm R h τ k true q)) u.op :=
  s.cuts_of_tests hl hc (compactTests_disk (D.plane_local (ν := ν) hμ e hd) R)
    (D.path_tests (ν := ν) hμ e hd hT hl s) (D.pulse_gluing (ν := ν) hμ e hd hT s u) u

theorem pulse_realizes (s : Speed R h τ k) (u : Frames S.net Ω h τ k) (v : Algebra.Vacuum Ω) :
    (Algebra.spatialGain Ω).cut.Realizes (full S.net Ω R h τ k) :=
  (D.pulse_cuts (ν := ν) hμ e hd hT hl hc s u).realizes v

end UniqueCFT.Entropy.Planar.Records
end
