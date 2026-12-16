module

public import UniqueCFT.Lattice.Erasure.Charge

/-!
# Protecting a window in the signed expansion

The hit event belongs to the disagreement graph. Requiring it while
exposing the opposite type only introduces a decreasing factor in the
agreement domain. Each term in the expansion can therefore keep an
intact buffer at the cost of one constant factor.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (h : V → ℝ) (x : V) (J A K : Finset V)

/-- Induced tilt in the agreement sector S due to a hit in its complement. -/
def armTilt (S : Finset V) : ℝ :=
  penalty |h| S * (if x ∈ S then 0 else fkConnection (doubled g) (Finset.univ \ S) {x} J)

theorem armTilt_nonneg : 0 ≤ armTilt g h x J := by
  intro S
  refine mul_nonneg (penalty_pos _ _).le ?_
  split
  · exact le_rfl
  · exact fkConnection_nonneg _ _ _ _

theorem armTilt_antitone : Antitone (armTilt g h x J) := by
  intro S T hst
  by_cases hx : x ∈ T
  · refine le_trans ?_ (armTilt_nonneg g h x J S)
    simp [armTilt, hx]
  · simp only [armTilt, hx, mt (@hst x) hx, ↓reduceIte]
    exact mul_le_mul (penalty_antitone (abs_nonneg h) hst)
      (fkConnection_mono _ (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hst) _ _)
      (fkConnection_nonneg _ _ _ _) (penalty_pos _ _).le

/-- A term in the field expansion with an auxiliary test on agreement bonds. -/
def windowTest (F : Finset E → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.powerset, armTilt g h x J S * (doubled g).Z (Finset.univ \ S) 0 *
    colorTest (doubled g) A (preferred h) S F

/-- A hit in the disagreement graph, with the agreement components from
the pinned sites kept disjoint from K. -/
def protectedHit : ℝ :=
  windowTest g h x J A (fun B => if Disjoint (g.reached B A) K then 1 else 0)

theorem windowTest_expand :
    sectorTest g h x (reaches g x J) =
      ∑ A ∈ Finset.univ.powerset, charge h A * windowTest g h x J A (fun _ => 1) := by
  unfold sectorTest windowTest
  simp only [fieldZ_expand, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun U _ => ?_
  by_cases hx : x ∈ S
  · simp [armTilt, hx]
  · have he : (∑ B ∈ ((doubled g).edges (Finset.univ \ S)).powerset,
        fkMass (doubled g) (Finset.univ \ S) B * reaches g x J B) =
        fkConnection (doubled g) (Finset.univ \ S) {x} J * (doubled g).Z (Finset.univ \ S) 0 := by
      rw [fkConnection, div_mul_cancel₀ _ ((doubled g).Z_pos _).ne']
      simp only [reaches, mul_ite, mul_one, mul_zero]
      rfl
    simp only [armTilt, hx, ↓reduceIte, he]
    ring

theorem windowTest_nonneg (F : Finset E → ℝ) (hf : 0 ≤ F) : 0 ≤ windowTest g h x J A F := by
  refine Finset.sum_nonneg fun S _ => mul_nonneg
    (mul_nonneg (armTilt_nonneg _ _ _ _ S) ((doubled g).Z_pos _).le) ?_
  unfold colorTest
  split
  · exact Finset.sum_nonneg fun B _ => mul_nonneg (fkWiredMass_nonneg _ _ _ _) (hf B)
  · exact le_rfl

theorem protectedHit_le :
    protectedHit g h x J A K ≤ windowTest g h x J A (fun _ => 1) := by
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (armTilt_nonneg _ _ _ _ S) ((doubled g).Z_pos _).le)
  unfold colorTest
  split
  · refine Finset.sum_le_sum fun B _ => mul_le_mul_of_nonneg_left ?_
      (fkWiredMass_nonneg _ _ _ _)
    dsimp only
    split <;> norm_num
  · exact le_rfl

theorem windowTest_decompose :
    windowTest g h x J A (fun _ => 1) =
      protectedHit g h x J A K +
        windowTest g h x J A (joins (doubled g) A K) := by
  unfold protectedHit windowTest
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← mul_add]
  unfold colorTest
  split
  · rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [← mul_add]
    have he : fkConnects (doubled g) A K B ↔ ¬Disjoint (g.reached B A) K :=
      fkConnects_iff g A K B
    by_cases hb : Disjoint (g.reached B A) K <;> simp [joins, he, hb]
  · simp

theorem windowTest_le_protected (hd : fkWiredConnection g Finset.univ A K ≤ 1 / 4) :
    windowTest g h x J A (fun _ => 1) ≤ 2 * protectedHit g h x J A K := by
  have hu : windowTest g h x J A (joins (doubled g) A K) ≤
      2 * fkWiredConnection g Finset.univ A K * windowTest g h x J A (fun _ => 1) :=
    signed_arm_le g A K Finset.univ (preferred h) (armTilt g h x J)
      (armTilt_nonneg _ _ _ _) (armTilt_antitone _ _ _ _) (Finset.subset_univ _)
  have hn := windowTest_nonneg g h x J A (fun _ => 1) (fun _ => zero_le_one)
  linarith only [hu, windowTest_decompose g h x J A K, mul_le_mul_of_nonneg_right hd hn]

end UniqueCFT.Erasure

end
