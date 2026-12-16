module

public import UniqueCFT.Conformal.Strict.Panel
public import UniqueCFT.Conformal.Strict.Transport
public import UniqueCFT.Conformal.Strict.Diagonal
public import UniqueCFT.Conformal.WordVacuum

/-! Vanishing spatial fee has a single representative in the smaller
algebra. This proves the strictness input to relative commutant
transport without any assumption of faithful finite marginals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open UniqueCFT.Modular FiniteChain
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H}

/-- The two vacuum conjugations represent every observable of the
larger algebra when the spatial increment vanishes. -/
theorem spatialRepresents (hΩ : ‖Ω‖ = 1) : (spatialGain Ω).Represents Ω := by
  apply represents_of_finite hΩ
  intro Q L F n e hn hd h hF hQ hQ' hL hL' hi f Y Z hf hY hZ he
  let s := Sample.pure Ω
  let u := s.expand e hn
  let r : Panel H := ⟨![s,u,u]⟩
  have h₀ : (r.row 0).form = expect Ω := Sample.pure_form Ω
  have h₁ : (r.row 1).form = e.average (expect Ω) := by
    rw [← h₀]
    exact s.expand_form e hn
  have hs : (r.row 0).support ≤ (r.row 1).support := s.support_le e hn
  obtain ⟨a⟩ := nonempty_corner (r.algebra (join F Q)) r.vacuum
  obtain ⟨b⟩ := nonempty_corner (r.algebra (join F L)) r.vacuum
  exact r.coefficient_of_information hΩ e hn hd h hF h₀ h₁ hs a b hi
    (mul_mem (le_join_left _ _ hf) (le_join_right _ _ hY))
    (mul_mem (le_join_left _ _ hf) (le_join_right _ _ hZ))
    (Panel.diagonal_eq e r h₁ a b hQ hQ' hL hL' (hF.mono le_rfl h) hF hn hf hY hZ he)

/-- Vanishing spatial fee forces equality of the two algebras. -/
theorem spatial_strict (hΩ : ‖Ω‖ = 1) {Q L X : VonNeumannAlgebra H}
    (h : Q ≤ L) (ha : Apart L X) (hQ : Cyclic Q Ω) (hX : Cyclic X Ω)
    (ht : (spatialGain Ω).test X) (hz : chargeAt Ω Q L X = 0) : L = Q :=
  Gain.Represents.strict (spatialRepresents hΩ) h ha hQ hX ht hz

section

variable [TopologicalSpace.SeparableSpace H]
    {P Q X U V : VonNeumannAlgebra H}

/-- Relative closure propagates under a finite exterior fee. -/
theorem spatial_transport (hΩ : ‖Ω‖ = 1) (hpq : P ≤ Q) (hq : Apart Q X)
    (hpΩ : Cyclic P Ω) (hxΩ : Cyclic X Ω) (hx : (spatialGain Ω).test X)
    (cp : ClosedOver P X) (hf : chargeAt Ω (cap Q X) (cap P X) X ≠ ⊤) :
    ClosedOver Q X :=
  (vacuum hΩ).chain.transport (vacuum hΩ).dual (spatialRepresents hΩ)
    hpq hq hpΩ hxΩ hx cp hf

/-- Expand a tube using only the exterior fee and the narrower tube
identity. -/
theorem spatial_expand (hΩ : ‖Ω‖ = 1) (hpq : P ≤ Q) (hq : Apart Q X)
    (hpΩ : Cyclic P Ω) (hxΩ : Cyclic X Ω) (hx : (spatialGain Ω).test X)
    (hu : Apart U X) (hp : P = cap U X) (eq₁ : join P X = U.commutant)
    (eq₂ : join Q X = V.commutant) (hf : chargeAt Ω V U X ≠ ⊤) :
    Q = cap V X :=
  (vacuum hΩ).chain.expand (vacuum hΩ).dual (spatialRepresents hΩ)
    hpq hq hpΩ hxΩ hx hu hp eq₁ eq₂ hf

end
end UniqueCFT.Entropy.PulseWord.Algebra
end
