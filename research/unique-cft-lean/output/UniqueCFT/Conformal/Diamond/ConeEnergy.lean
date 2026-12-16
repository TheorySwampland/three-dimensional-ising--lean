module

public import UniqueCFT.Conformal.Diamond.Cone
public import UniqueCFT.Conformal.Domain.Group
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! Realization of the polarized cap readings by the actual Stone
generators. Only the common-domain inclusion for each long diamond
is required. A short interval receives no operator assertion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open UniqueCFT.Modular Complex
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : ℝ}

namespace Domain

variable (U : OneParameterUnitaryGroup E) (hd : (D : Set E) ⊆ U.generatorDomain)

/-- A common domain maps linearly into the domain of the Stone generator. -/
def embedDomain (hd : (D : Set E) ⊆ U.generatorDomain) : D →ₗ[ℂ] U.generator.domain where
  toFun x := ⟨x.val, by
    change x.val ∈ U.generatorDomainSubmodule
    exact (show x.val ∈ (U.generatorDomainSubmodule : Set E) by
      rw [U.generatorDomainSubmodule_carrier]
      exact hd x.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def domainMap (hd : (D : Set E) ⊆ U.generatorDomain) : D →ₗ[ℂ] E where
  toFun x := U.generator (embedDomain U hd x)
  map_add' x y := by rw [map_add]; exact U.generator.map_add' _ _
  map_smul' c x := by rw [map_smul,RingHom.id_apply]; exact U.generator.map_smul' _ _

theorem energy_real {x : E} (hx : x ∈ U.generatorDomain) :
    (⟪x,energy U x⟫_ℂ).im = 0 := by
  have h := hasDerivAt_energy U hx
  have ht := HasDerivAt.inner ℂ h h
  have hu (t : ℝ) : ⟪U.U t x,U.U t x⟫_ℂ = ⟪x,x⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, norm_orbit U, inner_self_eq_norm_sq_to_K]
  simp only [hu,U.zero,one_apply_eq_self] at ht
  have he := congrArg Complex.re (ht.unique (hasDerivAt_const _ _))
  rw [inner_smul_right, inner_smul_left, ← inner_conj_symm (energy U x) x, add_re,
    conj_I, neg_mul, neg_re, I_mul_re, I_mul_re, conj_im, zero_re] at he
  linarith

/-- The restriction of a physical generator, with its real diagonal. -/
def restrictedEnergy (hd : (D : Set E) ⊆ U.generatorDomain) : symmetricPart D :=
  ⟨domainMap U hd, fun x => by
    change (⟪x.val,U.generator (embedDomain U hd x)⟫_ℂ).im = 0
    rw [← energy_eq_generator]
    exact energy_real U (hd x.property)⟩

theorem restrictedEnergy_apply (ξ : D) :
    (restrictedEnergy U hd).val ξ = energy U ξ.val :=
  (energy_eq_generator U (embedDomain U hd ξ)).symm

theorem restrictedEnergy_derivative (ξ : D) :
    HasDerivAt (fun t => U.U t ξ.val) (skewValue ξ (restrictedEnergy U hd)) 0 := by
  change HasDerivAt _ (I • (restrictedEnergy U hd).val ξ) _
  rw [restrictedEnergy_apply]
  exact hasDerivAt_energy U (hd ξ.property)

end Domain

/-- Modular spaces of all admissible finite diamonds. -/
abbrev LongLine (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (L : ℝ) :=
  ∀ _T a : ℝ, L < a → StandardSubspace E

/-- Scalar reading at one domain vector. Only long intervals are used
by the two-ended cap transform. -/
def lineReading (S : LongLine E L) (ξ : E) (T a : ℝ) :=
  if h : L < a then (⟪ξ, Domain.energy (group (S T a h)) ξ⟫_ℂ).re else 0

namespace LongLine

/-- The same linear domain works for every admissible finite diamond. -/
def Common (S : LongLine E L) (D : Submodule ℂ E) : Prop :=
  ∀ T a h, (D : Set E) ⊆ (group (S T a h)).generatorDomain

/-- The geometric hypotheses refer only to the physical diagonal values. -/
def Heights (S : LongLine E L) (D : Submodule ℂ E) : Prop :=
  ∀ ξ ∈ D, ∃ (p : ℝ) (q : ℝ → ℝ), Geometry.Cone.AxisHeights L p q (lineReading S ξ)

variable {S : LongLine E L}

def operators (hc : S.Common D) (T a : ℝ) : symmetricPart D :=
  if h : L < a then Domain.restrictedEnergy _ (hc T a h) else 0

theorem operators_apply (hc : S.Common D) {T a : ℝ} (h : L < a) (ξ : D) :
    (operators hc T a).val ξ = Domain.energy (group (S T a h)) ξ.val := by
  rw [operators, dite_eq_left h, Domain.restrictedEnergy_apply]

theorem expectation_eq (hc : S.Common D) (ξ : D) (T a : ℝ) :
    expectation ξ (operators hc T a) = lineReading S ξ.val T a := by
  by_cases h : L < a
  · change (⟪ξ.val,(operators hc T a).val ξ⟫_ℂ).re = _
    rw [operators_apply hc h, lineReading, dite_eq_left h]
  · rw [operators, dite_eq_right h, map_zero, lineReading, dite_eq_right h]

theorem cap_line (hc : S.Common D) (h : S.Heights D) : CapLine L (operators hc) := by
  intro ξ
  simp only [expectation_eq hc]
  exact h ξ.val ξ.property

theorem derivative (hc : S.Common D) {T a : ℝ} (h : L < a) (ξ : D) :
    HasDerivAt (fun t => motion (S T a h) t ξ.val) (skewValue ξ (operators hc T a)) 0 := by
  rw [operators, dite_eq_left h]
  exact Domain.restrictedEnergy_derivative _ (hc T a h) ξ

end LongLine
end UniqueCFT.Diamond
end
