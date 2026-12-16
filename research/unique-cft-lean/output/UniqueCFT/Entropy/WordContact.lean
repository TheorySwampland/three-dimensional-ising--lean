module

public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.WordJoint

/-!
# Lower semicontinuity of contact information at a fixed disk

Finite matrix factors exhaust the two limiting arms from within. Each
fixed factor must eventually lie in the corresponding moving arm. The
arms themselves may vary in either direction. All subtractions in the
proof involve only mutual information with a finite side.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Filter Topology
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D L R : VonNeumannAlgebra H} {Ω : H}

/-- A finite two-arm measurement at a fixed central disk. -/
structure Contact (Ω : H) (D : VonNeumannAlgebra H) where
  left : VonNeumannAlgebra H
  right : VonNeumannAlgebra H
  separate : Apart (join D left) right
  finite : chargeAt Ω D (join D left) right ≠ ⊤

namespace Contact

def amount (t : Contact Ω D) : ℝ := (chargeAt Ω D (join D t.left) t.right).toReal

theorem nonneg (t : Contact Ω D) : 0 ≤ t.amount := ENNReal.toReal_nonneg

/-- Read a finite pair of interior tests. -/
theorem read_le (t : Contact Ω D) (hΩ : ‖Ω‖ = 1) (hl : L ≤ t.left)
    (hr : R ≤ t.right) (hf : Factor R) :
    (change Ω R D (join D L)).toReal ≤ t.amount := by
  apply ENNReal.toReal_mono t.finite
  apply le_trans _ (change_le hf hr _ _ _)
  apply ENNReal.ofReal_mono
  exact sub_le_sub (hf.mutual_mono hΩ (join_mono le_rfl hl)
    (t.separate.symm.mono hr le_rfl)) le_rfl

theorem monotone (hΩ : ‖Ω‖ = 1) {s t : Contact Ω D}
    (hl : s.left ≤ t.left) (hr : s.right ≤ t.right) : s.amount ≤ t.amount := by
  apply ENNReal.toReal_mono t.finite
  apply chargeAt_le
  intro A ha hA
  apply le_trans _ (change_le ha (hA.trans hr) _ _ _)
  apply ENNReal.ofReal_mono
  exact sub_le_sub (ha.mutual_mono hΩ (join_mono le_rfl hl)
    (t.separate.symm.mono (hA.trans hr) le_rfl)) le_rfl

/-- A pair of fixed finite tests already witnesses every strict lower
bound for the complete contact. -/
theorem exists_interior (t : Contact Ω D) (hΩ : ‖Ω‖ = 1) (hp : SequenceTransfer Ω)
    {A B : ℕ → VonNeumannAlgebra H} (ha : Matrices atTop A t.left)
    (hb : Matrices atTop B t.right) {a : ℝ} (he : a < t.amount) :
    ∃ i j, a < (change Ω (B j) D (join D (A i))).toReal := by
  have h₀ := Transfers.tendsto (hp hb) hb (le_join_left _ _) t.separate
  obtain ⟨j, hj⟩ := (((ENNReal.tendsto_toReal t.finite).comp h₀).eventually_const_lt he).exists
  have h₁ := (ha.adjoin D Ω).mutual_tendsto hΩ (hb.factor j)
    (t.separate.symm.mono (hb.subset j) le_rfl)
  have h₂ := ENNReal.tendsto_ofReal (h₁.sub_const (mutualInfo Ω (B j) D))
  have ht := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h₂
  obtain ⟨i, hi⟩ := (ht.eventually_const_lt hj).exists
  exact ⟨i, j, hi⟩

/-- The geometric input is eventual inclusion of fixed interior tests. -/
structure Inside (t : Contact Ω D) (s : ℕ → Contact Ω D) where
  A : ℕ → VonNeumannAlgebra H
  B : ℕ → VonNeumannAlgebra H
  left : Matrices atTop A t.left
  right : Matrices atTop B t.right
  eventually_left : ∀ i, ∀ᶠ n in atTop, A i ≤ (s n).left
  eventually_right : ∀ j, ∀ᶠ n in atTop, B j ≤ (s n).right

theorem Inside.lower {t : Contact Ω D} {s : ℕ → Contact Ω D} (h : t.Inside s)
    (hΩ : ‖Ω‖ = 1) (hp : SequenceTransfer Ω) {a : ℝ} (ha : a < t.amount) :
    ∀ᶠ n in atTop, a < (s n).amount := by
  obtain ⟨i, j, he⟩ := t.exists_interior hΩ hp h.left h.right ha
  filter_upwards [h.eventually_left i, h.eventually_right j] with n hl hr
  exact he.trans_le ((s n).read_le hΩ hl hr (h.right.factor j))

end Contact
end UniqueCFT.Entropy.PulseWord.Algebra
end
