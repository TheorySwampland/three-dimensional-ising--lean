module

public import UniqueCFT.Lattice.Observation.Fourth
public import UniqueCFT.Lattice.Erasure.Fourth
public import UniqueCFT.Lattice.Mixing.Covariance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
A zero-field buffer between the measured block and both the common real
field and the pinned terminal. The exterior tilt is nonnegative even for
a signed field. A two-block cross ratio therefore transfers the fourth
moment from the free system to each conditional system separately.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

open UniqueCFT.Mixing UniqueCFT.Observation

variable {V : Type*} [Fintype V] [DecidableEq V]
  (J : V → V → ℝ) (h : V → ℝ) (x : V) (a : Bool)

/-- The common real field and the terminal condition as a single tilt. -/
def pinTilt (h : V → ℝ) (x : V) (a : Bool) (σ : V → Bool) : ℝ :=
  if σ x = a then Real.exp (∑ i, h i * DSS.sgn (σ i)) else 0

omit [DecidableEq V] in
theorem pinTilt_nonneg (σ : V → Bool) : 0 ≤ pinTilt h x a σ := by
  unfold pinTilt
  split <;> positivity

omit [DecidableEq V] in
theorem pinTilt_local {T : Finset V} (hx : x ∈ T) (hh : ∀ i ∉ T, h i = 0) :
    SpinLocal T (pinTilt h x a) := by
  intro σ τ he
  have hs : (∑ i, h i * DSS.sgn (σ i)) = ∑ i, h i * DSS.sgn (τ i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [he i hi]
    · rw [hh i hi, zero_mul, zero_mul]
  rw [pinTilt, he x hx, hs, pinTilt]

omit [DecidableEq V] in
theorem mass_mul_pinTilt (σ : V → Bool) :
    DSS.mass J 0 σ * pinTilt h x a σ = pinMass J h x a σ := by
  unfold pinTilt pinMass
  by_cases hs : σ x = a
  · rw [ite_eq_left hs, ite_eq_left hs, ← DSS.mass_field_add, zero_add]
  · simp only [ite_eq_right hs, mul_zero]

theorem average_pinTilt (F : (V → Bool) → ℝ) :
    DSS.average J 0 (fun σ => F σ * pinTilt h x a σ) =
      (pinPart J h x a / DSS.part J 0) * ∑ σ, pinnedLaw J h x a σ * F σ := by
  have he : DSS.average J 0 (fun σ => F σ * pinTilt h x a σ) =
      (∑ σ, pinMass J h x a σ * F σ) / DSS.part J 0 := by
    unfold DSS.average
    simp only [mul_comm (F _) (pinTilt _ _ _ _), ← mul_assoc, mass_mul_pinTilt]
    congr! 3
  rw [he]
  simp only [pinnedLaw, div_mul_eq_mul_div, ← Finset.sum_div]
  have ha := pinPart_pos J h x a
  have hJ := DSS.part_pos J 0
  field_simp

theorem pinned_test_le {I T : Finset V} {C : ℝ}
    (hx : x ∈ T) (hh : ∀ i ∉ T, h i = 0) (hC : 1 ≤ C)
    (hb : CrossRatioBound (blockWeight J 0 I T) C)
    {F : (V → Bool) → ℝ} (hf : SpinLocal I F) (hn : ∀ σ, 0 ≤ F σ) :
    (∑ σ, pinnedLaw J h x a σ * F σ) ≤ C * DSS.average J 0 F := by
  have he : DSS.average J 0 (pinTilt h x a) = pinPart J h x a / DSS.part J 0 := by
    simpa only [one_mul, mul_one, pinnedLaw_sum] using average_pinTilt J h x a (fun _ => 1)
  have hm := average_mul_le_of_crossRatio hb hC hf
    (pinTilt_local h x a hx hh) hn (pinTilt_nonneg h x a)
  rw [average_pinTilt, he, mul_comm (C * _)] at hm
  exact le_of_mul_le_mul_left hm (div_pos (pinPart_pos _ _ _ _) (DSS.part_pos _ _))

private theorem half_difference_fourth (s t : ℝ) :
    ((s - t) / 2) ^ 4 ≤ (s ^ 4 + t ^ 4) / 2 := by
  have he : (s ^ 4 + t ^ 4) / 2 - ((s - t) / 2) ^ 4 =
      ((s + t) ^ 4 + 6 * (s + t) ^ 2 * (s - t) ^ 2) / 16 := by ring
  rw [← sub_nonneg, he]
  positivity

private theorem pair_half_sum {Ω : Type*} [Fintype Ω] (p q F : Ω → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1) :
    Mixture.pairMean p q (fun i j => (F i + F j) / 2) =
      ((∑ i, p i * F i) + ∑ j, q j * F j) / 2 := by
  have he (i j : Ω) : p i * q j * ((F i + F j) / 2) =
      (p i * F i * q j + p i * (q j * F j)) / 2 := by ring
  simp only [Mixture.pairMean, he, ← Finset.sum_div, Finset.sum_add_distrib,
    ← Finset.mul_sum, hq, mul_one, ← Finset.sum_mul, hp, one_mul]

/-- A fourth-moment bound for each single layer also bounds the normalized
spin difference in the product of opposite terminal conditions. -/
theorem opposite_fourth_of_pinned {I : Finset V} {K : ℝ}
    (ha : ∀ b, (∑ σ, pinnedLaw J h x b σ * blockSpin I σ ^ 4) ≤ K) :
    opposite J h x (fun σ τ => (∑ i ∈ I, delta i σ τ) ^ 4) ≤ K := by
  let F (σ : V → Bool) := blockSpin I σ ^ 4
  calc
    _ ≤ Mixture.pairMean (pinnedLaw J h x true) (pinnedLaw J h x false)
        (fun σ τ => (F σ + F τ) / 2) := by
      refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ =>
        mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (pinnedLaw_nonneg _ _ _ _ _) (pinnedLaw_nonneg _ _ _ _ _))
      simp only [delta, ← Finset.sum_div, Finset.sum_sub_distrib]
      exact half_difference_fourth (blockSpin I σ) (blockSpin I τ)
    _ ≤ _ := by
      rw [pair_half_sum _ _ F (pinnedLaw_sum J h x true) (pinnedLaw_sum J h x false)]
      unfold F
      linarith only [ha true, ha false]

/-- Both opposite signs have the same uniform comparison constant. -/
theorem opposite_fourth_le {I T : Finset V} {C : ℝ}
    (hx : x ∈ T) (hh : ∀ i ∉ T, h i = 0) (hC : 1 ≤ C)
    (hb : CrossRatioBound (blockWeight J 0 I T) C) :
    opposite J h x (fun σ τ => (∑ i ∈ I, delta i σ τ) ^ 4) ≤
      C * DSS.average J 0 (fun σ => blockSpin I σ ^ 4) := by
  let F (σ : V → Bool) := blockSpin I σ ^ 4
  have hf : SpinLocal I F := by
    intro σ τ he
    exact congrArg (· ^ 4) (Finset.sum_congr rfl fun i hi => congrArg DSS.sgn (he i hi))
  have ha (b : Bool) := pinned_test_le J h x b hx hh hC hb hf (fun σ => by unfold F; positivity)
  exact opposite_fourth_of_pinned J h x ha

/-- Uniform fourth-moment reduction to a zero-field two-point sum. -/
theorem volume_fourth_le {U L : Type} [Fintype U] [DecidableEq U]
    [Fintype L] [DecidableEq L] (G : RandomCurrent.Graph U L)
    (g : U → ℝ) (y : U) (v : ℝ) {I T : Finset U} {C : ℝ}
    (hy : y ∈ T) (hh : ∀ i ∉ T, g i = 0) (hC : 1 ≤ C)
    (hb : CrossRatioBound (blockWeight (IsingI.Harnack.coupling G) 0 I T) C) :
    opposite (IsingI.Harnack.coupling G) g y
      (fun σ τ => volume G y I v σ τ ^ 4) ≤
      C * (3 * (∑ i ∈ I, ∑ j ∈ I, DSS.correlation (IsingI.Harnack.coupling G) 0 i j) ^ 2) /
        v ^ 4 := by
  refine (volume_fourth G g y I v).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (opposite_fourth_le _ g y hy hh hC hb).trans
    (mul_le_mul_of_nonneg_left (average_block_fourth _ I
      (IsingI.Harnack.coupling_nonneg G)) (zero_le_one.trans hC))

end UniqueCFT.Erasure
end
