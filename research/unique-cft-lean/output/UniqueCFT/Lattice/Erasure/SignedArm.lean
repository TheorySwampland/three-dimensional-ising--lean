module

public import UniqueCFT.Lattice.Erasure.Boundary
public import UniqueCFT.Lattice.Mixing.Crossing

/-!
# Buffer survival with a signed boundary

A signed boundary may be incompatible with some edge configurations.
That restriction, any additional per-site penalty, and the event of
a disagreement crossing all bias the remaining agreement domain
downwards. Hence the conditional cost of an agreement arm is at most
its cost in the reference measure with a single wired boundary.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (A K D : Finset V)

private theorem reference_to_forced (hs : A ∪ K ⊆ D) :
    (∑ S ∈ D.powerset, reference g A D S * referenceCross g A K S) /
      (∑ S ∈ D.powerset, reference g A D S) ≤
    (∑ S ∈ D.powerset, forcedWeight g g D ∅ ∅ A K S * fkWiredConnection g S A K) /
      (∑ S ∈ D.powerset, forcedWeight g g D ∅ ∅ A K S) := by
  have hn := reference_pos g A (Finset.union_subset_iff.mp hs).1
  have hf := forcedWeight_sum_pos g g D ∅ ∅ A K (by simpa using hs)
  apply (div_le_div_iff₀ hn hf).mpr
  have he := powerset_positive D (reference g A D) (referenceCross g A K) (secondTilt g A K)
    (reference_nonneg g A D) (reference_lattice g A D) (referenceCross_nonneg g A K)
    (secondTilt_nonneg g A K) (referenceCross_mono g A K) (secondTilt_mono g A K)
  simp only [reference_tilt] at he
  refine he.trans ?_
  rw [mul_comm _ (∑ S ∈ D.powerset, reference g A D S)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_comm (referenceCross _ _ _ _), ← mul_assoc, reference_tilt]
  exact mul_le_mul_of_nonneg_left (referenceCross_le g A K S)
    (forcedWeight_nonneg _ _ _ _ _ _ _ _)

/-- The reference arm is controlled by the separately wired two-point
function of the original, undoubled graph. -/
theorem reference_bound (hs : A ∪ K ⊆ D) :
    (∑ S ∈ D.powerset, reference (doubled g) A D S * referenceCross (doubled g) A K S) /
      (∑ S ∈ D.powerset, reference (doubled g) A D S) ≤ 2 * fkWiredConnection g D A K := by
  by_cases h : A.Nonempty ∧ K.Nonempty
  · obtain ⟨⟨a, ha⟩, k, hk⟩ := h
    refine (reference_to_forced (doubled g) A K D hs).trans ?_
    rw [forced_sum g D hs, forced_pair_sum g D ha hk hs,
      mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ D.card ≠ 0), replicaWiredPair g D ha hk]
    exact div_le_self (mul_nonneg (by norm_num) (fkWiredConnection_nonneg _ _ _ _))
      (le_add_of_nonneg_right (sq_nonneg _))
  · have he (B : Finset E) : ¬fkConnects (doubled g) A K B := by
      rintro ⟨a, ha, b, hb, _⟩
      exact h ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    simpa [referenceCross, fkWiredExpectation, joins, he] using
      mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) (fkWiredConnection_nonneg g D A K)

/-- Signed color sum with the pin set required to lie in S. -/
def colorTest (η : V → Bool) (S : Finset V) (F : Finset E → ℝ) : ℝ :=
  if A ⊆ S then
    ∑ B ∈ (g.edges S).powerset, fkWiredMass g S (colors A η) B * F B
  else 0

theorem colorTest_one (η : V → Bool) (S : Finset V) :
    colorTest g A η S (fun _ => 1) =
      if A ⊆ S then fkWiredZ g S (colors A η) else 0 := by
  simp only [colorTest, mul_one, fkWiredMass_sum]

theorem colorTest_ref (η : V → Bool) (S : Finset V) {F : Finset E → ℝ}
    (hf : 0 ≤ F) (hm : Monotone F) :
    colorTest g A η S F ≤
      colorTest g A η S (fun _ => 1) * fkWiredExpectation g S (fkWired A ∅) F := by
  rw [colorTest_one, colorTest]
  split
  · rw [mul_comm]
    exact (div_le_iff₀ (fkWiredZ_pos g S (P := colors A η) ⟨η, fun _ _ => rfl⟩)).mp
      (color_test_le g A η S hf hm)
  · simp

/-- Negative association for signed pinning and an arbitrary decreasing
tilt P, expressed without dividing by the probability of the tilt. -/
theorem signed_arm_le (η : V → Bool) (P : Finset V → ℝ) (hp : 0 ≤ P)
    (hm : Antitone P) (hs : A ∪ K ⊆ D) :
    (∑ S ∈ D.powerset, P S * (doubled g).Z (D \ S) 0 *
      colorTest (doubled g) A η S (joins (doubled g) A K)) ≤
      (2 * fkWiredConnection g D A K) * (∑ S ∈ D.powerset,
        P S * (doubled g).Z (D \ S) 0 * colorTest (doubled g) A η S (fun _ => 1)) := by
  let G := doubled g
  let u (S : Finset V) := reference G A D S
  let t (S : Finset V) := P S * (fkWiredZ G S (colors A η) / fkWiredZ G S (fkWired A ∅))
  have hz (S : Finset V) : 0 ≤ fkWiredZ G S (colors A η) / fkWiredZ G S (fkWired A ∅) :=
    div_nonneg (fkWiredZ_pos G S ⟨η, fun _ _ => rfl⟩).le
      (fkWiredZ_pos _ _ (fkWired_nonempty _ _)).le
  have ht : 0 ≤ t := fun S => mul_nonneg (hp S) (hz S)
  have mt : Antitone t := fun S T h => mul_le_mul (hm h)
    (color_ratio_antitone G A η h) (hz T) (hp S)
  have he (S : Finset V) :
      P S * G.Z (D \ S) 0 * colorTest G A η S (fun _ => 1) = u S * t S := by
    unfold u t reference
    rw [colorTest_one]
    split
    · have ha := (fkWiredZ_pos G S (fkWired_nonempty A ∅)).ne'
      field_simp
    · simp
  have hn : 0 < ∑ S ∈ D.powerset, u S :=
    reference_pos G A (Finset.union_subset_iff.mp hs).1
  have hu : 0 ≤ u := reference_nonneg G A D
  have ht' := Finset.sum_nonneg (s := D.powerset) (f := fun S => u S * t S)
    (fun S _ => mul_nonneg (hu S) (ht S))
  have hneg := powerset_negative D u (referenceCross G A K) t hu (reference_lattice G A D)
    (referenceCross_nonneg G A K) ht (referenceCross_mono G A K) mt
  calc
    _ ≤ ∑ S ∈ D.powerset, u S * (referenceCross G A K S * t S) := by
      refine Finset.sum_le_sum fun S _ => ?_
      rw [mul_comm (referenceCross _ _ _ _), ← mul_assoc, ← he,
        mul_assoc (P S * G.Z (D \ S) 0) _ (referenceCross _ _ _ _)]
      exact mul_le_mul_of_nonneg_left
        (colorTest_ref G A η S (joins_nonneg G A K) (joins_mono G A K))
        (mul_nonneg (hp S) (G.Z_pos _).le)
    _ ≤ (2 * fkWiredConnection g D A K) * ∑ S ∈ D.powerset, u S * t S := by
      apply le_of_mul_le_mul_left _ hn
      refine hneg.trans ?_
      have hh := (div_le_iff₀ hn).mp (reference_bound g A K D hs)
      refine (mul_le_mul_of_nonneg_left hh ht').trans_eq ?_
      ring
    _ = _ := by simp only [← he]; rfl

end UniqueCFT.Erasure

end
