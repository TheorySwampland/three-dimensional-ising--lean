module

public import UniqueCFT.Entropy.Pulse.Increment
public import UniqueCFT.Entropy.Pulse.Tail

/-!
# The mixed increment for two unbounded rails

Only the common tail of the second rail is removed. In the first
order of the rectangle it is part of the test, so internal approximation
suffices. In the second order it is part of the varying inclusion, and
the exterior tail estimate supplies the additional upper bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q X Y U : VonNeumannAlgebra H}

/-- A common truncation of two nested rails. A single finite exterior
charge and eventual separation of the local tests control all tails. -/
structure RailTail (Ω : H) (X Y : VonNeumannAlgebra H) where
  subset : X ≤ Y
  large : VonNeumannAlgebra H
  tail : ℕ → VonNeumannAlgebra H
  inside : large ≤ X
  smaller : ∀ n, tail n ≤ large
  test : ∀ n, Approximable (tail n)
  first : Clears X tail
  second : Clears Y tail
  localTests : TailTests large tail
  finite : chargeAt Ω Y.commutant X.commutant large ≠ ⊤

namespace RailTail

variable [SeparableSpace H] (w : RailTail Ω X Y)

/-- Before removing the tail, neither absolute mutual information
is required to be finite. -/
theorem charge_tendsto (v : Vacuum Ω) (hu : (spatialGain Ω).test U)
    (ha : Apart Y U) (cx : ClosedOver X U) (cy : ClosedOver Y U) :
    Tendsto (fun n => chargeAt Ω (truncateRail X (w.tail n)) (truncateRail Y (w.tail n)) U)
      atTop (𝓝 (chargeAt Ω X Y U)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    simp only [chargeAt, lt_iSup_iff] at hr
    obtain ⟨A,hA,hAU,hr⟩ := hr
    have hay := ha.symm.mono hAU le_rfl
    have ht := ENNReal.tendsto_ofReal
      (((w.second.inner Ω).mutual_tendsto v.unit hA hay).sub
        ((w.first.inner Ω).mutual_tendsto v.unit hA (hay.mono le_rfl w.subset)))
    exact (ht.eventually_const_lt hr).mono fun _ h =>
      h.trans_le (change_le hA hAU _ _ _)
  · intro r hr
    have ht := (v.tail_tendsto w.subset w.inside w.smaller w.test
      w.first w.second w.localTests w.finite).const_add (chargeAt Ω X Y U)
    rw [add_zero] at ht
    exact (ht.eventually_lt_const hr).mono fun n h =>
      (v.truncate_charge_le w.subset ha hu (w.test n) ((w.smaller n).trans w.inside)
        cx cy).trans_lt h

/-- Pass the equality on finite windows to a mixed difference of
inclusion increments, avoiding subtraction of infinite quantities. -/
theorem balanced (v : Vacuum Ω) (hpq : P ≤ Q) (ha : Apart Q Y)
    (hp : (spatialGain Ω).test P) (hq : (spatialGain Ω).test Q)
    (cxp : ClosedOver X P) (cxq : ClosedOver X Q)
    (cyp : ClosedOver Y P) (cyq : ClosedOver Y Q)
    (hx : ∀ n, Approximable (truncateRail X (w.tail n)))
    (hy : ∀ n, Approximable (truncateRail Y (w.tail n)))
    (hf : ∀ᶠ n in atTop, FiniteInfo Ω Q (truncateRail Y (w.tail n))) :
    Balanced Ω P Q X Y := by
  have ht₁ := w.first.charge_test v.recovery hx hpq (ha.mono le_rfl w.subset)
  have ht₂ := w.second.charge_test v.recovery hy hpq ha
  have ht₃ := w.charge_tendsto v hp (ha.symm.mono le_rfl hpq) cxp cyp
  have ht₄ := w.charge_tendsto v hq ha.symm cxq cyq
  exact tendsto_nhds_unique_of_eventuallyEq (ht₁.add ht₄) (ht₃.add ht₂)
    (hf.mono fun n hn => hn.balanced v.unit v.recovery (spatial_approximable hp)
      (spatial_approximable hq) (hx n) (hy n) hpq (truncateRail_mono w.subset _)
      (ha.mono le_rfl (truncateRail_le _ _)))

end RailTail
end UniqueCFT.Entropy.PulseWord.Algebra
end
