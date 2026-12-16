module

public import UniqueCFT.Entropy.WordGain

/-!
# Relative commutant transport

For the strictness step we expose the vector-state input separately. A
zero increment must supply a single representative of each observable
which has the same mixed coefficients on the test algebra. Cyclicity then
gives equality of the operators on the whole Hilbert space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P Q X U V : VonNeumannAlgebra H} {Ω : H}

/-- The vacuum orbit of the algebra is dense. -/
def Cyclic (X : VonNeumannAlgebra H) (Ω : H) : Prop :=
  DenseRange (fun f : X => (f : H →L[ℂ] H) Ω)

theorem Cyclic.mono (h : Cyclic P Ω) (hpq : P ≤ Q) : Cyclic Q Ω := by
  intro y
  apply closure_mono _ (h y)
  rintro z ⟨f, rfl⟩
  exact ⟨⟨f.val, hpq f.property⟩, rfl⟩

/-- Commuting operators are determined by the mixed coefficients of a
cyclic vacuum. -/
theorem Cyclic.ext (h : Cyclic X Ω) {y z : H →L[ℂ] H}
    (hy : y ∈ X.commutant) (hz : z ∈ X.commutant)
    (he : ∀ f ∈ X, inner ℂ (f Ω) (y Ω) = inner ℂ (f Ω) (z Ω)) : y = z := by
  have h₀ : y Ω = z Ω := by
    apply ext_inner_left ℂ
    have e : (fun v : H => inner ℂ v (y Ω)) = fun v : H => inner ℂ v (z Ω) :=
      DenseRange.equalizer h (continuous_id.inner continuous_const)
        (continuous_id.inner continuous_const) (funext fun f => he f.val f.property)
    exact fun v => congrFun e v
  have e : (fun v => y v) = fun v => z v := by
    apply DenseRange.equalizer h y.continuous z.continuous
    funext f
    change y (f.val Ω) = z (f.val Ω)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hy _ f.property,
      ← VonNeumannAlgebra.mem_commutant_iff.mp hz _ f.property,
      mul_apply_eq_comp, mul_apply_eq_comp, h₀]
  exact ContinuousLinearMap.ext (fun v => congrFun e v)

namespace Gain

variable {G : Gain H}

/-- The required equality case of the finite-test information inequality.
The same representative must work for every observable of the test algebra. -/
def Represents (G : Gain H) (Ω : H) : Prop :=
  ∀ {Q L X : VonNeumannAlgebra H}, Q ≤ L → Apart L X → Cyclic Q Ω → Cyclic X Ω →
    G.test X → G.fee Q L X = 0 → ∀ y ∈ L, ∃ z ∈ Q,
      ∀ f ∈ X, inner ℂ (f Ω) (y Ω) = inner ℂ (f Ω) (z Ω)

theorem Represents.strict (hr : G.Represents Ω) (hpq : P ≤ Q) (hq : Apart Q X)
    (hpΩ : Cyclic P Ω) (hxΩ : Cyclic X Ω) (hx : G.test X) (he : G.fee P Q X = 0) :
    Q = P := by
  refine le_antisymm ?_ hpq
  intro y hy
  obtain ⟨z, hz, heq⟩ := hr hpq hq hpΩ hxΩ hx he y hy
  rw [hxΩ.ext (hq hy) (hq (hpq hz)) heq]
  exact hz

/-- Propagation is from the smaller tube toward the larger one. -/
theorem Chain.transport (h : G.Chain) (hd : G.Dual) (hr : G.Represents Ω)
    (hpq : P ≤ Q) (hq : Apart Q X) (hpΩ : Cyclic P Ω) (hxΩ : Cyclic X Ω)
    (hx : G.test X) (cp : ClosedOver P X) (hf : G.fee (cap Q X) (cap P X) X ≠ ⊤) :
    ClosedOver Q X := by
  have hz := h.zero_of_closed hd hpq hq hx cp hf
  have he := Represents.strict hr (le_cap_cap hq) (cap_apart _ _) (hpΩ.mono hpq) hxΩ hx hz
  exact (cap_cap Q X).symm.trans he

/-- The tube has the full exterior commutant when adjoining the second
wedge recovers the first commutant and relative closure holds. -/
theorem recover (hc : ClosedOver P X) (he : join P X = U.commutant) :
    P = cap U X := by
  have hh : cap P X = U := by rw [cap, he, VonNeumannAlgebra.commutant_commutant]
  exact hc.cap_cap_eq.symm.trans (congrArg (fun a => cap a X) hh)

/-- Expansion with a fixed second wedge. Only the exterior fee must be
finite. -/
theorem Chain.expand (h : G.Chain) (hd : G.Dual) (hr : G.Represents Ω)
    (hpq : P ≤ Q) (hq : Apart Q X) (hpΩ : Cyclic P Ω) (hxΩ : Cyclic X Ω) (hx : G.test X)
    (hu : Apart U X) (hp : P = cap U X) (eq₁ : join P X = U.commutant)
    (eq₂ : join Q X = V.commutant) (hf : G.fee V U X ≠ ⊤) :
    Q = cap V X := by
  have cp : ClosedOver P X := hp.symm ▸ closed_cap hu
  apply recover _ eq₂
  apply h.transport hd hr hpq hq hpΩ hxΩ hx cp
  simpa only [cap, eq₁, eq₂, VonNeumannAlgebra.commutant_commutant] using hf

end Gain
end UniqueCFT.Entropy.PulseWord.Algebra
end
