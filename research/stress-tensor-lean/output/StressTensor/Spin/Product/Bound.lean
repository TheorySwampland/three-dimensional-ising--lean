module

public import StressTensor.Spin.Product.Shell
import Mathlib.Tactic.Ring

/-! An exterior estimate with a first absolute moment on the right
tensorizes over the unchanged magnetic slots of a separated tuple. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open MeasureTheory QFTModel.Ising3D UniqueCFT UniqueCFT.Mixing
open UniqueCFT.Report.Response (arm arm_pos spin_local spin_abs size)
open UniqueCFT.Transfer (shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle radius_symm)

variable {ν : CriticalState} {R : ℕ} {A : Finset Site} {F : SpinConfiguration → ℝ}
  {ι : Type*} {c K : ℝ} {x : Site}

/-- A local insertion bounded by c against distant measurements costs
at most c times one magnetic arm per other insertion. -/
theorem exterior_product_bound (hR : 0 < R) (hc : 0 ≤ c)
    (hk : ∀ (y : Site) (σ : SpinConfiguration), |predicted ν R y σ| ≤ K * arm ν R)
    (hf : SpinLocal A F) (hx : ∀ z ∈ A, latticeRadius (z - x) ≤ R)
    (h : ∀ (S : Finset Site) (H : SpinConfiguration → ℝ), SpinLocal S H →
       (∀ w ∈ S, R ≤ latticeRadius (w - x)) →
       |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ c * size ν H)
    (s : Finset ι) (p : ι → Site)
    (hs : ∀ i ∈ s, 2 * R ≤ latticeRadius (p i - x))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * R ≤ latticeRadius (p i - p j)) :
    |∫ σ, F σ * (∏ i ∈ s, spinValue σ (p i)) ∂ν.val.toMeasure| ≤
      c * (K * arm ν R) ^ s.card := by
  have hA : ∀ i ∈ s, ∀ z ∈ A, R ≤ latticeRadius (z - p i) := by
    intro i hi z hz
    have ht := radius_triangle (p i) z x
    rw [radius_symm (p i) z] at ht
    have := hx z hz
    have := hs i hi
    omega
  have hS : ∀ w ∈ s.biUnion (fun i => shell (p i) R), R ≤ latticeRadius (w - x) := by
    intro w hw
    obtain ⟨i, hi, hw⟩ := Finset.mem_biUnion.mp hw
    exact shell_outside (hs i hi) hw
  rw [predict_product ν hR s p hf hA hp]
  exact (h _ _ (predicted_product_local ν R s p) hS).trans
    (mul_le_mul_of_nonneg_left (predicted_product_bound ν R hk s p) hc)

/-- An exact single-slot difference. No assumption that the coordinates
are distinct is needed to pull apart the finite product. -/
theorem slot_difference (ν : CriticalState) {m : ℕ} (i : Fin m) (p q : Fin m → Site)
    (hpq : ∀ j, j ≠ i → p j = q j) :
    (∫ σ, ∏ j, spinValue σ (p j) ∂ν.val.toMeasure) -
    (∫ σ, ∏ j, spinValue σ (q j) ∂ν.val.toMeasure) =
    ∫ σ, (spinValue σ (p i) - spinValue σ (q i)) *
      (∏ j ∈ Finset.univ.erase i, spinValue σ (p j)) ∂ν.val.toMeasure := by
  rw [← integral_sub ((product_local Finset.univ p).integrable ν.val)
    ((product_local Finset.univ q).integrable ν.val)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he : (∏ j ∈ Finset.univ.erase i, spinValue σ (q j)) =
      ∏ j ∈ Finset.univ.erase i, spinValue σ (p j) := by
    exact Finset.prod_congr rfl fun j hj => by rw [hpq j (Finset.mem_erase.mp hj).1]
  dsimp only
  rw [← Finset.mul_prod_erase _ (fun j => spinValue σ (p j)) (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => spinValue σ (q j)) (Finset.mem_univ i), he, sub_mul]

/-- If c controls the increment at one site in the original law, the
normalized increment of a full moment costs c and m−1 extra arms. -/
theorem slot_bound (hR : 0 < R) (hc : 0 ≤ c)
    (hk : ∀ (y : Site) (σ : SpinConfiguration), |predicted ν R y σ| ≤ K * arm ν R)
    {m : ℕ} (i : Fin m) (p q : Fin m → Site) (hpq : ∀ j, j ≠ i → p j = q j)
    (hs : ∀ j l, j ≠ l → 2 * R ≤ latticeRadius (p j - p l))
    (hi : latticeRadius (q i - p i) ≤ R)
    (h : ∀ (S : Finset Site) (H : SpinConfiguration → ℝ), SpinLocal S H →
       (∀ w ∈ S, R ≤ latticeRadius (w - p i)) →
       |∫ σ, (spinValue σ (p i) - spinValue σ (q i)) * H σ ∂ν.val.toMeasure| ≤
         c * arm ν R * size ν H)
    (z : NormalizationFactor) :
    |(z : ℝ) ^ m * ((∫ σ, ∏ j, spinValue σ (p j) ∂ν.val.toMeasure) -
        (∫ σ, ∏ j, spinValue σ (q j) ∂ν.val.toMeasure))| ≤
      c * ((z : ℝ) * arm ν R) ^ m * K ^ (m - 1) := by
  have hf : SpinLocal ({p i, q i} : Finset Site)
      (fun σ => spinValue σ (p i) - spinValue σ (q i)) := by
    intro σ τ e
    simp only [spinValue, e (p i) (by simp), e (q i) (by simp)]
  have hx : ∀ w ∈ ({p i, q i} : Finset Site), latticeRadius (w - p i) ≤ R := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · rw [sub_self, latticeRadius_eq_zero.mpr rfl]; exact Nat.zero_le _
    exact hi
  have hbound := exterior_product_bound hR (mul_nonneg hc (arm_pos ν R).le) hk hf hx h
    (Finset.univ.erase i) p (fun j hj => hs j i (Finset.mem_erase.mp hj).1)
    (fun j _ l _ => hs j l)
  rw [slot_difference ν i p q hpq, abs_mul, abs_of_pos (pow_pos z.property m)]
  refine (mul_le_mul_of_nonneg_left hbound (pow_pos z.property m).le).trans_eq ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    mul_pow K, mul_pow (z : ℝ)]
  have hp : arm ν R ^ (m - 1) * arm ν R = arm ν R ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ m from i.pos)]
  rw [← hp]
  ring

end StressTensor.Spin
end
