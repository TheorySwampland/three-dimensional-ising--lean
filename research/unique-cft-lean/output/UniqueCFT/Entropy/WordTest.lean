module

public import UniqueCFT.Entropy.WordInner
public import UniqueCFT.Entropy.WordGain

/-!
# Inclusion increments from finite matrix tests

The supremum is taken after subtracting the two finite measurements on
the same test algebra. Inner approximants never have to be increasing.
The transfer condition below compares individual finite observations
against the approximants and does not use their limiting supremum.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A P Q T X Y : VonNeumannAlgebra H} {Ω : H}

/-- A difference of two finite-side readings, embedded as a nonnegative
extended real. The test algebra is fixed in the two terms. -/
def change (Ω : H) (A P Q : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ENNReal.ofReal (mutualInfo Ω A Q - mutualInfo Ω A P)

/-- The full inclusion increment on the testing algebra. -/
def chargeAt (Ω : H) (P Q X : VonNeumannAlgebra H) : ℝ≥0∞ :=
  ⨆ A, ⨆ (_ : Factor A), ⨆ (_ : A ≤ X), change Ω A P Q

theorem change_le (ha : Factor A) (hx : A ≤ X) (Ω : H) (P Q : VonNeumannAlgebra H) :
    change Ω A P Q ≤ chargeAt Ω P Q X :=
  le_iSup_of_le A (le_iSup_of_le ha (le_iSup_of_le hx le_rfl))

theorem chargeAt_le {r : ℝ≥0∞}
    (h : ∀ A, Factor A → A ≤ X → change Ω A P Q ≤ r) : chargeAt Ω P Q X ≤ r :=
  iSup_le fun A => iSup_le fun ha => iSup_le (h A ha)

theorem chargeAt_mono (Ω : H) (P Q : VonNeumannAlgebra H) (h : X ≤ Y) :
    chargeAt Ω P Q X ≤ chargeAt Ω P Q Y :=
  chargeAt_le (fun _ ha hx => change_le ha (hx.trans h) _ _ _)

theorem change_add (hΩ : ‖Ω‖ = 1) (ha : Factor A) (hat : Apart A T)
    (hpq : P ≤ Q) (hqt : Q ≤ T) :
    change Ω A P T = change Ω A P Q + change Ω A Q T := by
  have h₁ := ha.mutual_mono hΩ hpq (hat.mono le_rfl hqt)
  have h₂ := ha.mutual_mono hΩ hqt hat
  rw [change, change, change, ← ENNReal.ofReal_add (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂),
    add_comm, sub_add_sub_cancel]

theorem chargeAt_subadditive (hΩ : ‖Ω‖ = 1) (ht : Apart T X)
    (hpq : P ≤ Q) (hqt : Q ≤ T) :
    chargeAt Ω P T X ≤ chargeAt Ω P Q X + chargeAt Ω Q T X := by
  apply chargeAt_le
  intro A ha hx
  rw [change_add hΩ ha (ht.symm.mono hx le_rfl) hpq hqt]
  exact add_le_add (change_le ha hx _ _ _) (change_le ha hx _ _ _)

variable {ι : Type*} {l : Filter ι} {S : ι → VonNeumannAlgebra H}

/-- Internal matrix factors and uniformly bounded strong-star recovery. -/
structure Matrices (l : Filter ι) (S : ι → VonNeumannAlgebra H)
    (X : VonNeumannAlgebra H) : Prop where
  factor : ∀ n, Factor (S n)
  subset : ∀ n, S n ≤ X
  recover : ∀ x ∈ X, ∃ (y : ι → H →L[ℂ] H) (K : ℝ),
    (∀ n, y n ∈ S n) ∧ (∀ n, ‖y n‖ ≤ K) ∧
    ∀ v : H, Tendsto (fun n => y n v) l (𝓝 (x v)) ∧
      Tendsto (fun n => (star (y n)) v) l (𝓝 ((star x) v))

def Approximable (X : VonNeumannAlgebra H) : Prop :=
  ∃ S : ℕ → VonNeumannAlgebra H, Matrices atTop S X

theorem Matrices.inner {X : VonNeumannAlgebra H} {S : ℕ → VonNeumannAlgebra H}
    (h : Matrices atTop S X) (Ω : H) : Inner Ω S X where
  subset := h.subset
  approx x hx := by
    obtain ⟨y, _, hy, _, hv⟩ := h.recover _ hx
    exact ⟨y, hy, hv Ω⟩

/-- The concrete gain used at a cut. -/
def vacuumGain (Ω : H) : Gain H := ⟨Approximable, chargeAt Ω⟩

/-- For each fixed finite test, the two readings can be transferred to the
approximating factors up to errors tending to zero. Only the difference
of the transferred readings must be bounded by the observed increment. -/
def Transfers (Ω : H) (l : Filter ι) (S : ι → VonNeumannAlgebra H)
    (X : VonNeumannAlgebra H) : Prop :=
  ∀ {A P Q}, Factor A → A ≤ X → P ≤ Q → Apart Q X →
    ∃ a b : ι → ℝ, Tendsto a l (𝓝 (mutualInfo Ω A P)) ∧
      Tendsto b l (𝓝 (mutualInfo Ω A Q)) ∧
      ∀ᶠ n in l, b n - a n ≤ mutualInfo Ω (S n) Q - mutualInfo Ω (S n) P

theorem Transfers.tendsto (h : Transfers Ω l S X) (hs : Matrices l S X)
    (hpq : P ≤ Q) (hq : Apart Q X) :
    Tendsto (fun n => change Ω (S n) P Q) l (𝓝 (chargeAt Ω P Q X)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    simp only [chargeAt, lt_iSup_iff] at hr
    obtain ⟨A, ha, hx, hr⟩ := hr
    obtain ⟨a, b, hap, hbq, hab⟩ := h ha hx hpq hq
    have hv := ENNReal.tendsto_ofReal (hbq.sub hap)
    filter_upwards [hv.eventually_const_lt hr, hab] with n hn hle
    exact hn.trans_le (ENNReal.ofReal_mono hle)
  · intro r hr
    exact Eventually.of_forall (fun n =>
      (change_le (hs.factor n) (hs.subset n) Ω P Q).trans_lt hr)

/-- All three increments are recovered on the same sequence. This rules
out a loss from exchanging a supremum with addition. -/
theorem Transfers.inclusion [l.NeBot] (h : Transfers Ω l S X) (hs : Matrices l S X)
    (hΩ : ‖Ω‖ = 1) (hpq : P ≤ Q) (hqt : Q ≤ T) (ht : Apart T X) :
    chargeAt Ω P T X = chargeAt Ω P Q X + chargeAt Ω Q T X := by
  refine tendsto_nhds_unique_of_eventuallyEq (Transfers.tendsto h hs (hpq.trans hqt) ht)
    ((Transfers.tendsto h hs hpq (ht.mono hqt le_rfl)).add (Transfers.tendsto h hs hqt ht)) ?_
  exact Eventually.of_forall (fun n =>
    change_add hΩ (hs.factor n) (ht.symm.mono (hs.subset n) le_rfl) hpq hqt)

end UniqueCFT.Entropy.PulseWord.Algebra
end
