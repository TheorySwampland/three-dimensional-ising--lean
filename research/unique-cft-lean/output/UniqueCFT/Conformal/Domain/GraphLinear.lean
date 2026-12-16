module

public import UniqueCFT.Conformal.Domain.GraphClosure
public import UniqueCFT.Conformal.Domain.Resolution
public import UniqueCFT.Conformal.Domain.Group

/-! The joint graph over commutant vectors is a complex linear space.
Only complex linearity of the modular action and of the commutant orbit
is needed besides the strong generator identities. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The commutant orbit of the vacuum is a complex linear space. -/
structure ComplexAction (M : ModularAction E) where
  linear : ∀ (t : ℝ) (a : ℂ) (x : E), M.V t (a • x) = a • M.V t x
  orbit : Submodule ℂ E
  orbit_iff : ∀ x, x ∈ orbit ↔ ∃ Y ∈ M.commutant, Y M.Ω = x

variable {M : ModularAction E}

theorem Resolution.derivative_eq (P : Resolution M) {x y : E}
    (h : HasDerivAt (fun t => M.V t x) y 0) :
    M.DifferentiableVector x ∧ M.J x = y := by
  have he := P.generator x y h
  exact ⟨by unfold ModularAction.DifferentiableVector; rw [he]; exact h, he⟩

variable [CompleteSpace E] (U : OneParameterUnitaryGroup E)

theorem energy_derivative_eq {x y : E} (h : HasDerivAt (fun t => U.U t x) (Complex.I • y) 0) :
    x ∈ U.generatorDomain ∧ energy U x = y := by
  refine ⟨mem_generatorDomain_of_hasDerivAt U h, ?_⟩
  rw [energy, h.deriv, inv_smul_smul₀ Complex.I_ne_zero]

/-- Complex linearity of the joint graph follows from taking orbit
derivatives. No regularity of the operators outside their domains enters. -/
def graphSubmodule (P : Resolution M) (L : ComplexAction M)
    (U : OneParameterUnitaryGroup E) : Submodule ℂ (E × E × E) where
  carrier := coreRows M (energy U) U.generatorDomain
  zero_mem' := by
    have hd : HasDerivAt (fun t => M.V t 0) 0 0 := by
      simpa using hasDerivAt_const (0 : ℝ) (0 : E)
    have hu : HasDerivAt (fun t => U.U t 0) (Complex.I • (0 : E)) 0 := by
      simpa using hasDerivAt_const (0 : ℝ) (0 : E)
    obtain ⟨h₁, h₂⟩ := P.derivative_eq hd
    obtain ⟨h₃, h₄⟩ := energy_derivative_eq U hu
    exact ⟨0, ⟨⟨h₁, (L.orbit_iff 0).mp L.orbit.zero_mem⟩, h₃⟩,
      by rw [row, h₂, h₄]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨x, ⟨⟨hx, hx'⟩, hxU⟩, rfl⟩ ⟨y, ⟨⟨hy, hy'⟩, hyU⟩, rfl⟩
    have hd : HasDerivAt (fun t => M.V t (x + y)) (M.J x + M.J y) 0 := by
      simp only [map_add]
      exact HasDerivAt.fun_add hx hy
    have hu : HasDerivAt (fun t => U.U t (x + y)) (Complex.I • (energy U x + energy U y)) 0 := by
      simp only [map_add, smul_add]
      exact (hasDerivAt_energy U hxU).fun_add (hasDerivAt_energy U hyU)
    obtain ⟨h₁, h₂⟩ := P.derivative_eq hd
    obtain ⟨h₃, h₄⟩ := energy_derivative_eq U hu
    exact ⟨x + y, ⟨⟨h₁, (L.orbit_iff _).mp (L.orbit.add_mem
        ((L.orbit_iff _).mpr hx') ((L.orbit_iff _).mpr hy'))⟩, h₃⟩,
      by rw [row, h₂, h₄]; rfl⟩
  smul_mem' := by
    rintro a _ ⟨x, ⟨⟨hx, hx'⟩, hxU⟩, rfl⟩
    have hd : HasDerivAt (fun t => M.V t (a • x)) (a • M.J x) 0 := by
      simp only [L.linear]
      exact HasDerivAt.const_smul a hx
    have hu : HasDerivAt (fun t => U.U t (a • x)) (Complex.I • a • energy U x) 0 := by
      simp only [map_smul, smul_comm Complex.I a]
      exact (hasDerivAt_energy U hxU).const_smul a
    obtain ⟨h₁, h₂⟩ := P.derivative_eq hd
    obtain ⟨h₃, h₄⟩ := energy_derivative_eq U hu
    exact ⟨a • x, ⟨⟨h₁, (L.orbit_iff _).mp (L.orbit.smul_mem a
        ((L.orbit_iff _).mpr hx'))⟩, h₃⟩, by rw [row, h₂, h₄]; rfl⟩

end UniqueCFT.Diamond.Domain
end
