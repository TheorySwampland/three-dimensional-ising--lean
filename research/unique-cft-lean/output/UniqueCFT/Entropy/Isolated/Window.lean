module

public import UniqueCFT.Entropy.Pulse.NotchTube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric tests on a finite strip

The left and right margins are kept separately. When a period is doubled,
the extra space on the right separates its negative translates from the
next, wider cap. The test itself stays at its original position.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse PulseWord.Algebra Set
open scoped ENNReal

def atX (x : ℝ) (A : Set ℂ) : Set ℂ := {z | z - (x:ℂ) ∈ A}

def prior (d e : ℝ) : Set ℂ := {z | z.re < -d ∧ 0 < z.im ∧ z.im < e}

def slice (L m d e : ℝ) : Set ℂ :=
  {z | m < z.re ∧ z.re < L-d ∧ 0 < z.im ∧ z.im < e}

variable {L m d e R x y u : ℝ} {A B : Set ℂ} {z : ℂ}

@[simp] theorem atX_zero (A : Set ℂ) : atX 0 A = A := by
  ext; simp [atX]

theorem atX_open (x : ℝ) (h : IsOpen A) : IsOpen (atX x A) :=
  h.preimage (continuous_id.sub continuous_const)

theorem atX_mono (x : ℝ) (h : A ⊆ B) : atX x A ⊆ atX x B :=
  fun _ hz => h hz

theorem atX_cap :
    z ∈ atX x (capWindow (2*R) L) ↔
      0 < z.im ∧ z.im < 2*R ∧ -capWidth (2*R) z.im < z.re-x ∧
      z.re-x < L+capWidth (2*R) z.im := by
  simp [atX,capWindow]

theorem atX_prior :
    z ∈ atX x (prior d e) ↔ z.re-x < -d ∧ 0 < z.im ∧ z.im < e := by
  simp [atX,prior]

theorem atX_slice :
    z ∈ atX x (slice L m d e) ↔
      m < z.re-x ∧ z.re-x < L-d ∧ 0 < z.im ∧ z.im < e := by
  simp [atX,slice]

theorem slice_self (L m e : ℝ) : slice L m m e = shallowWindow L m e := rfl

theorem slice_subset (hd : m ≤ d) : slice L m d e ⊆ shallowWindow L m e :=
  fun _ hz => ⟨hz.1,hz.2.1.trans_le (sub_le_sub_left hd _),hz.2.2⟩

theorem atX_slice_inside (hm : 0 < m) (hd : m ≤ d) (he : e < R) :
    atX x (slice L m d e) ⊆ atX x (capWindow (2*R) L) :=
  atX_mono _ ((slice_subset hd).trans (shallow_inside hm he))

theorem cap_above (x R L : ℝ) : atX x (capWindow (2*R) L) ⊆ above 0 :=
  fun _ hz => (atX_cap.mp hz).1

theorem width_lt (hm : 0 < m) (hR : 0 < R) (h : 2*R*e < m^2)
    (_hu : 0 < u) (he : u < e) : capWidth (2*R) u < m := by
  apply (Real.sqrt_lt' hm).mpr
  nlinarith only [h,mul_lt_mul_of_pos_left he (mul_pos two_pos hR),sq_nonneg u]

theorem prior_disjoint (hm : 0 < m) (hR : 0 < R) (h : 2*R*e < m^2)
    (hg : x-d ≤ y-m) :
    Disjoint (atX x (prior d e)) (atX y (capWindow (2*R) L)) := by
  rw [disjoint_left]
  intro z hz hw
  obtain ⟨ha,hb,hc⟩ := atX_prior.mp hz
  linarith only [ha,hg,(atX_cap.mp hw).2.2.1,width_lt hm hR h hb hc]

theorem slice_left_disjoint (hm : 0 < m) (hd : m ≤ d) (hR : 0 < R)
    (h : 2*R*e < m^2) (hxy : x + L ≤ y) :
    Disjoint (atX x (slice L m d e)) (atX y (capWindow (2*R) u)) := by
  apply Disjoint.mono_left _ (prior_disjoint (x := y) (d := m) hm hR h le_rfl)
  intro z hz
  obtain ⟨_,ha,hb,hc⟩ := atX_slice.mp hz
  exact atX_prior.mpr ⟨by linarith only [ha,hd,hxy],hb,hc⟩

theorem slice_right_disjoint (hm : 0 < m) (hR : 0 < R)
    (h : 2*R*e < m^2) (hxy : y + u ≤ x) :
    Disjoint (atX x (slice L m d e)) (atX y (capWindow (2*R) u)) := by
  rw [disjoint_left]
  intro z hz hw
  obtain ⟨ha,_,hb,hc⟩ := atX_slice.mp hz
  linarith only [ha,hxy,(atX_cap.mp hw).2.2.2,width_lt hm hR h hb hc]

theorem previous_slice (hxy : x + L ≤ y) :
    atX x (slice L m d e) ⊆ atX y (prior d e) := by
  intro z hz
  obtain ⟨_,ha,hb,hc⟩ := atX_slice.mp hz
  exact atX_prior.mpr ⟨by linarith only [ha,hxy],hb,hc⟩

/-- The one-period estimate after removing the far half-plane. -/
def PeriodBound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (R L m d e c : ℝ) : Prop :=
  ∀ x : ℝ, chargeAt Ω (join (M (above 0)).commutant (M (atX x (prior d e))))
    (M (atX x (capWindow (2*R) L))).commutant (M (atX x (slice L m d e))) ≤
    ENNReal.ofReal (L*c)

end UniqueCFT.Entropy.Isolated
end
