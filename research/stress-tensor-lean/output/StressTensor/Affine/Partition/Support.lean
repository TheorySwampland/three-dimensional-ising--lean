module

public import StressTensor.Affine.Partition.Centered
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Support preservation for the localized velocity. The extra pointwise
vanishing holds individually, before the sum over centres is taken. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open Filter QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {w s : ℕ} {l B : ℝ} {o : Site} {v : Site → Point 2}

/-- A single hat requires a bound on the values only in its own support. -/
theorem localized_hat (hl : 0 < l) (hw : 0 < (w:ℝ)) (hs : l*s ≤ 8*(w:ℝ))
    (x : Site) {L : ℝ} (hL : 0 ≤ L)
    (hval : ∀ i, (latticeRadius (i-x):ℝ) < w → ∀ d, |v i d| ≤ L*s)
    (hdif : ∀ i j d, |v i d - v j d| ≤ L*latticeRadius (i-j)) :
    (∀ i d, |(weight w x i • v i) d| ≤ L*s) ∧
    ∀ i j d, |(weight w x i • v i) d-(weight w x j • v j) d| ≤
      (1+24/l)*L*latticeRadius (i-j) := by
  have hu (i : Site) (hi : weight w x i ≠ 0) :=
    hval i (lt_of_not_ge fun h => hi (weight_zero hw x i h))
  constructor
  · intro i d
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (weight_nonneg ..)]
    by_cases hi : weight w x i = 0
    · rw [hi, zero_mul]
      positivity
    exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le hw x i)).trans (hu i hi d)
  intro i j d
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact (localized_difference (weight_nonneg ..) (weight_le hw x j)
    (mul_nonneg hL (Nat.cast_nonneg _)) (fun hi => hu i hi d)
    (fun hj => hu j hj d) (fun _ _ => hdif i j d)).trans (difference_cost hl hL hw hs x i j)

theorem centered_support (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ o : Site, ∀ D : Finset Site, (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
      ∀ B : ℝ, 0 ≤ B → ∀ v : Site → Point 2, (∀ d, |v o d| ≤ B*s) →
      (∀ i j d, |v i d-v j d| ≤ 3*B*latticeRadius (i-j)) →
      ∃ (J : Finset Site) (u : Site → Site → Point 2),
        (J.card:ℝ) ≤ C*M^3 ∧ Packed J s C ∧
        (∀ x ∈ J, (latticeRadius (x-o):ℝ) ≤ (M+1)*s) ∧
        (∀ i ∈ D, ∑ x ∈ J, u x i = v i) ∧
        (∀ x ∈ J, ∀ i d, |u x i d| ≤ H*B*((latticeRadius (x-o):ℝ)+s)) ∧
        (∀ x ∈ J, ∀ i j d, |u x i d-u x j d| ≤
          H*B*((latticeRadius (x-o):ℝ)/s+1)*latticeRadius (i-j)) ∧
        (∀ x ∈ J, ∀ i, l*s/2 ≤ (latticeRadius (i-x):ℝ) → u x i=0) ∧
        (∀ x ∈ J, ∀ i, v i = 0 → u x i = 0) := by
  refine ⟨(1+24/l)*4,8*(32/l+1)^3,by positivity,by positivity,?_⟩
  filter_upwards [mesh hl, eventually_gt_atTop 0] with s h hs
  obtain ⟨w,hw,h₁,h₂⟩ := h
  intro M hM o D hD B hb v hu hv
  obtain ⟨J,hcard,hp,hx,hsum⟩ := packed_grid hl hl' hM hw h₁ h₂ o D hD
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  let L (x : Site) := 4*B*((latticeRadius (x-o):ℝ)/s+1)
  have he (x) : L x * s = 4*B*((latticeRadius (x-o):ℝ)+s) := by
    dsimp [L]
    field_simp
  have hval (x i : Site) (hi : (latticeRadius (i-x):ℝ) < w) (d : Fin 3) :
      |v i d| ≤ L x * s := by
    have ht : (latticeRadius (i-o):ℝ) ≤ (latticeRadius (i-x):ℝ) + latticeRadius (x-o) := by
      exact_mod_cast IsingI.Harnack.radius_triangle i x o
    have hd : (latticeRadius (i-o):ℝ) ≤ (latticeRadius (x-o):ℝ) + s := by
      linarith only [ht,hi,h₂,mul_le_mul_of_nonneg_right hl' hs'.le,hs']
    have ha := abs_add_le (v i d - v o d) (v o d)
    rw [sub_add_cancel] at ha
    rw [he]
    linarith only [ha, hv i o d, hu d, mul_le_mul_of_nonneg_left hd hb,
      mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (latticeRadius (x-o)))]
  have hdif (x i j : Site) (d : Fin 3) :
      |v i d-v j d| ≤ L x*latticeRadius (i-j) := by
    refine (hv i j d).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    dsimp [L]
    linarith only [hb, show 0 ≤ B*((latticeRadius (x-o):ℝ)/s) by positivity]
  have hpiece (x : Site) := localized_hat hl hw h₁ x (show 0 ≤ L x by dsimp [L]; positivity)
    (hval x) (hdif x)
  refine ⟨J, fun x i => weight w x i • v i, hcard, ?_, hx, ?_, ?_, ?_, ?_, ?_⟩
  · intro p P hP
    refine (hp p P hP).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hP) _))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro i hi
    rw [← Finset.sum_smul, hsum i hi, one_smul]
  · intro x _ i d
    refine ((hpiece x).1 i d).trans ?_
    rw [he, mul_assoc (1+24/l) 4 B, mul_assoc (1+24/l)]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · intro x _ i j d
    exact ((hpiece x).2 i j d).trans_eq (by dsimp [L]; ring)
  · intro x _ i hi
    simp only [weight_zero hw x i (by linarith), zero_smul]
  · intro x _ i hi
    simp only [hi, smul_zero]

end StressTensor.Affine.Partition
end
