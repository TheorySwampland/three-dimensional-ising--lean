module

public import UniqueCFT.Conformal.Diamond.ConeEnergy

/-! Purely scalar cap hypotheses on a common domain imply both the
separating property of the vacuum at the unbounded future cone and
the interior formula for its actual generator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.LongLine

open UniqueCFT.Modular Filter Domain
open scoped Topology

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {D : Submodule ℂ E} {L : ℝ} {S : LongLine E L}
    {U : OneParameterUnitaryGroup E}

/-- Difference of the two interior diamond generators on a vector. -/
def difference (S : LongLine E L) {R : ℝ} (hR : L < 2*R) (x : E) :=
  energy (group (S (R/2-R) (2*R) hR)) x - energy (group (S (-R/2-R) (2*R) hR)) x

/-- The time derivative, with the sign U(t) = exp(itH). -/
def InteriorGenerator (S : LongLine E L) (U : OneParameterUnitaryGroup E) (D : Submodule ℂ E) :=
  ∀ (R : ℝ) (hR : L < 2*R), ∀ x ∈ D,
    HasDerivAt (fun t => U.U t x) (Complex.I • S.difference hR x) 0

theorem InteriorGenerator.energy_eq (h : S.InteriorGenerator U D)
    {R : ℝ} (hR : L < 2*R) {x : E} (hx : x ∈ D) :
    x ∈ U.generatorDomain ∧ energy U x = S.difference hR x := by
  have hd := h R hR x hx
  exact ⟨mem_generatorDomain_of_hasDerivAt U hd, by
    rw [energy, hd.deriv, inv_smul_smul₀ Complex.I_ne_zero]⟩

variable {M : VonNeumannAlgebra E} {N : ι → VonNeumannAlgebra E} {Ω : E}
    {l : Filter ι} [l.NeBot] {r : ι → ℝ}

variable (hd : Dense (D : Set E)) (hc : S.Common D) (ha : S.Heights D)
    (h : Cyclic M Ω)
    (k : ∀ i, Cyclic (N i) Ω) (k' : ∀ i, Cyclic (N i).commutant Ω)
    (hcore : CoreFor (eventual N l) M) (hn : ∀ᶠ i in l, N i ≤ M)
    (hr : Tendsto r l atTop)
    (hs : ∀ i (hi : L < r i), standard (k i) (k' i) = S 0 (r i) hi)

include hc k k' hr hs

omit [l.NeBot] in
private theorem finite_derivative (ξ : D) : ∀ᶠ i in l,
    HasDerivAt (fun t => motion (standard (k i) (k' i)) t ξ.val)
      (skewValue ξ (operators hc 0 (r i))) 0 := by
  filter_upwards [hr.eventually (eventually_gt_atTop L)] with i hi
  rw [hs i hi]
  exact derivative hc hi ξ

include hd ha h hcore hn

theorem cyclic_dual : Cyclic M.commutant Ω :=
  (cap_line hc ha).cyclic_dual hd h k k' hcore hn hr (finite_derivative hc k k' hr hs)

theorem interior_generator (h' : Cyclic M.commutant Ω) :
    S.InteriorGenerator (group (standard h h')) D := by
  intro R hR x hx
  let ξ : D := ⟨x,hx⟩
  have hv := (cap_line hc ha).derivative_interior hd h k k' hcore hn hr h'
    (finite_derivative hc k k' hr hs) hR ξ
  change HasDerivAt (fun t => motion (standard h h') t ξ.val)
    (Complex.I • (operators hc (R/2-R) (2*R)).val ξ -
      Complex.I • (operators hc (-R/2-R) (2*R)).val ξ) 0 at hv
  rw [operators_apply hc hR,operators_apply hc hR,← smul_sub] at hv
  exact hv

theorem intercept_energy (h' : Cyclic M.commutant Ω) {a : ℝ} (h₁ : L < a)
    {x : E} (hx : x ∈ D) :
    let h₂ : L < 2*a := by linarith [(cap_line hc ha).base]
    x ∈ (group (standard h h')).generatorDomain ∧
      energy (group (standard h h')) x =
        (2:ℝ) • energy (group (S 0 (2*a) h₂)) x - energy (group (S 0 a h₁)) x := by
  let ξ : D := ⟨x,hx⟩
  have hv := (cap_line hc ha).derivative_intercept hd h k k' hcore hn hr h'
    (finite_derivative hc k k' hr hs) h₁ ξ
  have h₂ : L < 2*a := by linarith [(cap_line hc ha).base]
  change HasDerivAt (fun t => (group (standard h h')).U t x)
    (Complex.I • (capIntercept (operators hc) 0 a).val ξ) 0 at hv
  refine ⟨mem_generatorDomain_of_hasDerivAt _ hv,?_⟩
  rw [energy,hv.deriv,inv_smul_smul₀ Complex.I_ne_zero,capIntercept]
  change (2:ℝ) • (operators hc 0 (2*a)).val ξ - (operators hc 0 a).val ξ = _
  rw [operators_apply hc h₂,operators_apply hc h₁]

theorem future : ∃ h' : Cyclic M.commutant Ω,
    S.InteriorGenerator (group (standard h h')) D := by
  have h' := cyclic_dual hd hc ha h k k' hcore hn hr hs
  exact ⟨h',interior_generator hd hc ha h k k' hcore hn hr hs h'⟩

end UniqueCFT.Diamond.LongLine
end
