module

public import UniqueCFT.Entropy.Pulse.Hull
public import UniqueCFT.Entropy.Pulse.Uniform
public import UniqueCFT.Entropy.Pulse.Comparison

/-!
# Passing rectangular charges to affine backgrounds

The positive and negative parts of the background give two different
exhaustions. The smaller test uses a fixed interior opening and an
increasing sequence of opposite wedges. The larger test is exhausted
directly from within. All other signs are bounded between these two.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {P Q A B X Y : VonNeumannAlgebra H}

/-- The region below the positive part. The same opening is used for
all truncations of the remote background. -/
structure FromAbove (Ω : H) (P Q X B : VonNeumannAlgebra H) where
  core : VonNeumannAlgebra H
  opening : VonNeumannAlgebra H
  wedge : VonNeumannAlgebra H
  test : ℕ → VonNeumannAlgebra H
  inner : ℕ → VonNeumannAlgebra H
  subset : core ≤ P
  rejoin : join core opening = Q
  apart : Apart core opening
  opening_approx : Approximable opening
  approx : Approximable X
  finite_approx : ∀ n, Approximable (test n)
  finite : chargeAt Ω core Q B ≠ ⊤
  lower : ∀ n, X ≤ test n
  upper : ∀ n, test n ≤ B
  inside : ∀ n, inner n ≤ wedge
  generate : wedge ≤ limitHull inner
  relative : join core X = cap wedge opening
  finite_relative : ∀ n, join core (test n) = cap (inner n) opening

/-- The region below the negative part. Only ordinary generation is
needed, with no uniform continuity of the absolute information. -/
structure FromBelow (Y : VonNeumannAlgebra H) where
  test : ℕ → VonNeumannAlgebra H
  inside : ∀ n, test n ≤ Y
  approx : ∀ n, Approximable (test n)
  generate : Y ≤ limitHull test

variable [SeparableSpace H]

theorem FromAbove.tendsto (d : FromAbove Ω P Q X B) (v : Vacuum Ω)
    (hpq : P ≤ Q) (hb : Apart Q B) (ha : Approximable B) :
    Tendsto (fun n => chargeAt Ω P Q (d.test n)) atTop (𝓝 (chargeAt Ω P Q X)) := by
  have hx := (d.lower 0).trans (d.upper 0)
  have hf : chargeAt Ω d.core Q X ≠ ⊤ :=
    ne_top_of_le_ne_top d.finite (chargeAt_mono _ _ _ hx)
  apply v.charge_tendsto_interval d.subset hpq (hb.mono le_rfl hx) d.approx
    d.finite_approx d.lower (fun n => hb.mono le_rfl (d.upper n)) hf
  suffices hl : Tendsto (fun n => chargeAt Ω d.core (join d.core d.opening) (d.test n))
      atTop (𝓝 (chargeAt Ω d.core (join d.core d.opening) X)) by
    simpa only [d.rejoin] using hl
  rw [← d.rejoin] at hb
  apply v.charge_tendsto_added d.opening_approx d.approx ha d.finite_approx d.apart hb hx
    d.lower d.upper (by rw [d.rejoin]; exact d.finite)
  intro F hf hF
  simp only [d.relative, d.finite_relative]
  exact limitHull.mutual_cap d.generate v.unit d.inside hf hF

theorem FromBelow.tendsto (d : FromBelow Y) (v : Vacuum Ω) (hpq : P ≤ Q) (hy : Apart Q Y) :
    Tendsto (fun n => chargeAt Ω P Q (d.test n)) atTop (𝓝 (chargeAt Ω P Q Y)) :=
  limitHull.charge d.generate v.recovery d.inside d.approx hpq hy

omit [SeparableSpace H] in
theorem chargeAt_sandwich (Ω : H) (P Q : VonNeumannAlgebra H)
    (hx : X ≤ A) (hy : A ≤ Y)
    (he : chargeAt Ω P Q X = chargeAt Ω P Q B) (he' : chargeAt Ω P Q Y = chargeAt Ω P Q B) :
    chargeAt Ω P Q A = chargeAt Ω P Q B :=
  le_antisymm ((chargeAt_mono _ _ _ hy).trans_eq he') (he.symm.le.trans (chargeAt_mono _ _ _ hx))

theorem chargeAt_affine (v : Vacuum Ω) (hpq : P ≤ Q) (hb : Apart Q B) (ha : Approximable B)
    (hx : X ≤ A) (hy : A ≤ Y) (hq : Apart Q Y)
    (d : FromAbove Ω P Q X B) (d' : FromBelow Y)
    (he : ∀ᶠ n in atTop, Nonempty (Bracket Ω P Q (d.test n) B))
    (he' : ∀ᶠ n in atTop, Nonempty (Bracket Ω P Q (d'.test n) B)) :
    chargeAt Ω P Q A = chargeAt Ω P Q B := by
  apply chargeAt_sandwich Ω P Q hx hy
  · exact tendsto_nhds_unique_of_eventuallyEq (d.tendsto v hpq hb ha) tendsto_const_nhds
      (he.mono fun _ hn => hn.some.eq v hpq hb)
  · exact tendsto_nhds_unique_of_eventuallyEq (d'.tendsto v hpq hq) tendsto_const_nhds
      (he'.mono fun _ hn => hn.some.eq v hpq hb)

end UniqueCFT.Entropy.PulseWord.Algebra
end
