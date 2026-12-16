module

public import UniqueCFT.Lattice.Fusion.Detector
public import UniqueCFT.Lattice.Fusion.Estimate
public import UniqueCFT.Analysis.Fusion.Array
import Mathlib.Tactic.Ring

/-!
# First and second moments of shell occupation

The two endpoint units are independent. With left unit p and right unit q,
the entire sector is measured in units q/p. A visit in the middle carries
the reciprocal ordinary two-point weight of its site.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E : Type} [DecidableEq V] {ι : Type*}

def sample (S : Finset ι) (z : ι → V) (h : ι → ℝ) : Finset V → ℝ :=
  ((S.card : ℝ)⁻¹) • visits S z (fun i => (h i)⁻¹)

theorem detector_sample {S : Finset ι} {z : ι → V} {h : ι → ℝ} {B : Finset V}
    (hz : ∀ i ∈ S, z i ∈ B) (hh : ∀ i ∈ S, 0 < h i) :
    Detector B (sample S z h) :=
  (Detector.weighted hz (fun i hi => inv_nonneg.mpr (hh i hi).le)).smul (by positivity)

theorem sample_sum (S : Finset ι) (z : ι → V) (h : ι → ℝ) :
    sample S z h = ((S.card : ℝ)⁻¹) •
      ∑ i ∈ S, (h i)⁻¹ • (fun K : Finset V => if z i ∈ K then (1 : ℝ) else 0) := by
  ext K
  simp [sample, visits]

variable [Fintype V] [Fintype E] [DecidableEq E]
    (g : Graph V E) (D : Finset V) (a b : V) (p q : ℝ)

def sector : (Finset V → ℝ) →ₗ[ℝ] ℝ := (p / q) • leg g D a b

theorem sector_apply (F : Finset V → ℝ) :
    sector g D a b p q F = (p / q) * leg g D a b F := rfl

theorem sector_mono (hp : 0 ≤ p) (hq : 0 ≤ q) : Monotone (sector g D a b p q) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (leg_mono g D a b h) (div_nonneg hp hq)

theorem sector_sample (S : Finset ι) (z : ι → V) (h : ι → ℝ) :
    sector g D a b p q (sample S z h) =
      avg S (fun i => (p * g.corrIn D a (z i) / h i) * (g.corrIn D (z i) b / q)) := by
  rw [sector_apply, sample, map_smul, smul_eq_mul, leg_visits, avg, mul_left_comm,
    Finset.mul_sum]
  apply congrArg ((S.card : ℝ)⁻¹ * ·)
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem sector_single_pair (hp : 0 ≤ p) (hq : 0 ≤ q) (x y : V) :
    sector g D a b p q ((fun K => if x ∈ K then 1 else 0) *
      (fun K => if y ∈ K then 1 else 0)) ≤
      p / q * (g.corrIn D a x * g.corrIn D x y * g.corrIn D y b +
        g.corrIn D a y * g.corrIn D y x * g.corrIn D x b) := by
  rw [sector_apply]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hp hq)
  have he : (fun K : Finset V => if x ∈ K then (1 : ℝ) else 0) *
      (fun K => if y ∈ K then 1 else 0) =
      (fun K => if x ∈ K ∧ y ∈ K then 1 else 0) := by
    ext K
    by_cases hx : x ∈ K <;> by_cases hy : y ∈ K <;> simp [hx, hy]
  rw [he]
  exact g.sourced_visitTwo_le D a b x y

def twice (A B : ι → ℝ) (P : ι → ι → ℝ) (i j : ι) :=
  A i * P i j * B j + A j * P j i * B i

theorem sector_pair (hp : 0 ≤ p) (hq : 0 ≤ q)
    (S T : Finset ι) (z : ι → V) (h : ι → ℝ)
    (hs : ∀ i ∈ S, 0 < h i) (ht : ∀ j ∈ T, 0 < h j) :
    sector g D a b p q (sample S z h * sample T z h) ≤
      avg₂ S T (twice (fun i => p * g.corrIn D a (z i) / h i)
        (fun j => g.corrIn D (z j) b / q)
        (fun i j => g.corrIn D (z i) (z j) / h j)) := by
  rw [sample_sum, sample_sum, smul_mul_assoc, mul_smul_comm]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, map_sum, avg₂, avg]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he := sector_single_pair g D a b p q hp hq (z i) (z j)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (inv_nonneg.mpr (hs i hi).le)) (inv_nonneg.mpr (ht j hj).le)).trans_eq ?_
  unfold twice
  ring

end UniqueCFT.Fusion

end
