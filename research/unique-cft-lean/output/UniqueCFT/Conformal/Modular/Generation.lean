module

public import UniqueCFT.Analysis.Modular.Generation.Matrix
public import UniqueCFT.Conformal.Modular.Covariance
public import UniqueCFT.Entropy.WordConjugation

/-! The real smooth vacuum core implies invariance under the modular
automorphisms and exchange with the full commutant by the modular
conjugation. Both identities use only the core on the original side. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Geometry.Wedge Entropy.PulseWord.Algebra Filter Complex
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {B : ℂ → E →L[ℂ] E}

/-- The polar antiunitary packaged for transport of concrete algebras. -/
def modularConjugation (S : StandardSubspace E) : Conjugation E where
  act := conjugation S
  twice := polar_twice S
  inner_eq := conjugation_inner S

theorem modularConjugation_vacuum (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    (modularConjugation (standard h h')).act Ω = Ω :=
  polar_vacuum (S := standard h h') (vacuum_mem M Ω)
    (commutant_le M Ω (vacuum_mem M.commutant Ω))

namespace SmoothCore

variable (hc : SmoothCore h h')

include hc

/-- The vacuum prescription for the orbit agrees with conjugation as
an operator identity. -/
theorem motion_action (hB : SmoothFamily h h' B) (t : ℝ) :
    (unitary (standard h h') t).conjStarAlgEquiv (B 0) =
      B (-(t : ℂ) * I / (2 * Real.pi)) := by
  let U := unitary (standard h h') t
  let z := -(t : ℂ) * I / (2 * Real.pi)
  suffices he : U.conjStarAlgEquiv.symm (B z) = B 0 by
    exact (U.conjStarAlgEquiv.eq_symm_apply.mp he.symm)
  apply hc.equalizer
  intro C hC
  apply hc.ext_inner
  intro A hA
  change ⟪A 0 Ω, U.symm (B z (U (C 0 Ω)))⟫_ℂ = _
  rw [← U.inner_map_map (A 0 Ω) (U.symm _), U.apply_symm_apply]
  exact hA.motion_matrix hB hC t

/-- Modular automorphisms preserve the entire algebra. -/
theorem automorphism (t : ℝ) : conjugate (unitary (standard h h') t) M = M := by
  have hi (s : ℝ) : M ≤ conjugate (unitary (standard h h') s)⁻¹ M := by
    apply hc.inclusion
    intro A hA
    rw [mem_conjugate]
    change (unitary (standard h h') s).conjStarAlgEquiv (A 0) ∈ M
    rw [hc.motion_action hA]
    exact hA.mem _
  refine le_antisymm (conjugate_le.mpr (hi t)) ?_
  simpa only [unitary_neg, inv_inv] using hi (-t)

/-- On the core, the reflected operator acts on the right. -/
theorem reflection_action (hB : SmoothFamily h h' B) :
    (modularConjugation (standard h h')).push (B 0) ∈ M.commutant := by
  apply hc.commutant
  intro A hA
  apply hc.ext_inner
  intro C hC
  rw [Conjugation.push_apply, Conjugation.push_apply, modularConjugation_vacuum]
  change _ = ⟪C 0 Ω, A 0 (polar (standard h h') (B 0 Ω))⟫_ℂ
  rw [hB.reflect]
  exact hA.reflection_matrix hB hC

theorem conjugation_commutes (B : E →L[ℂ] E) (hb : B ∈ M) :
    (modularConjugation (standard h h')).push B ∈ M.commutant :=
  hc.inclusion (N := (modularConjugation (standard h h')).image M.commutant)
    (fun _ hA => hc.reflection_action hA) hb

/-- The reverse inclusion uses the same core. Its reflected real
vectors are dense in the real vacuum space of the commutant. -/
theorem conjugation_image :
    (modularConjugation (standard h h')).image M = M.commutant := by
  let J := modularConjugation (standard h h')
  refine le_antisymm ?_ ?_
  · intro T hT
    have ht := hc.conjugation_commutes (J.push T) hT
    rwa [Conjugation.push_twice] at ht
  · have h'' : Cyclic M.commutant.commutant Ω := by
      rw [VonNeumannAlgebra.commutant_commutant]
      exact h
    apply inclusion_of_real_approx h''
    intro x hx
    have hm : J.act x ∈ localSpace M Ω := by
      apply (polar_mem_iff (S := standard h h')).mp
      change polar (standard h h') (polar (standard h h') x) ∈ _
      rw [polar_twice]
      exact commutant_le M Ω hx
    obtain ⟨A, hA, ht⟩ := hc _ hm
    refine ⟨fun n => J.push (A n 0), fun n => ⟨hc.reflection_action (hA n),
      J.push_mem_image ((hA n).mem 0), ?_⟩, ?_⟩
    · rw [IsSelfAdjoint, ← J.push_star, (hA n).selfAdjoint.star_eq]
    · have hs := (J.act.continuous.tendsto _).comp ht
      rw [J.twice] at hs
      refine hs.congr fun n => ?_
      rw [Conjugation.push_apply, show J.act Ω = Ω from modularConjugation_vacuum h h']
      rfl

end SmoothCore
end UniqueCFT.Modular
end
