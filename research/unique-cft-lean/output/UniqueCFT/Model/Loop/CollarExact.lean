module

public import UniqueCFT.Lattice.Collar.Envelope
public import UniqueCFT.Model.Loop.MeshExact
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith

/-! Choose a single radius for both finite meshes. The two four-term
exactness tests in the original and rotated frames exclude at most a
countable subset of the available open interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.FixedArmLimit

open Entropy Entropy.Sweep Entropy.Pulse GNS.Spectrum Geometry.Collar.Probe Set Metric
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a t : ℕ → ℝ}
    {R : WightmanFamily 2} {α r b δ ℓ : ℝ}
    {hμ : IsSubsequentialScalingLimit ν p a μ} {hR : IsWightmanReconstruction μ R}

theorem exists_probe_envelope (h : FixedArmLimit hμ hR α t)
    (g : Short r b δ ℓ) (hh : 0 < ℓ) :
    ∃ U V, Envelope r b δ ℓ U V ∧
      Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r) U V ∧
      Curve.ExactUnions (planeNet (completedGround hμ hR).net) (ball 0 r)
        (swung b U) (swung b V) := by
  obtain ⟨c,hc,P,Q,hpq⟩ := g.meshes hh
  have ht : c < 2*c := by linarith only [hc]
  obtain ⟨s,h₁,h₂⟩ := exists_between ht
  obtain ⟨hp,hq⟩ := hpq s ⟨h₁,h₂⟩
  have he := h.patch_exceptions g.initial hp.finite hq.finite
  have hf := h.patch_exceptions g.initial (hp.finite.image (rotation (swivel b)))
    (hq.finite.image (rotation (swivel b)))
  by_contra hn
  apply ht.not_ge
  apply Cardinal.Real.Ioo_countable_iff.mp
  apply (he.union hf).mono
  intro u hu
  by_contra hw
  obtain ⟨hx,hy⟩ := hpq u hu
  refine hn ⟨_,_,g.envelope hx hy,by_contra fun h₁ => hw (.inl h₁),?_⟩
  rw [swung,swung,rotate_patch,rotate_patch]
  exact by_contra fun h₂ => hw (.inr h₂)

end UniqueCFT.FixedArmLimit
end
