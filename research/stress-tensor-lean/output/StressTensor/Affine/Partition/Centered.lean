module

public import StressTensor.Affine.Partition.Main
public import StressTensor.Affine.Partition.Decay
public import StressTensor.Affine.Partition.Velocity
import IsingI.Harnack.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! For an affine field the cost of each piece is controlled by its
own centre. This retains summability against a second, independent
distance weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Partition

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero)
open IsingI.Harnack (radius_triangle)

def Pieces (l H C B : ℝ) (s : ℕ) (M : ℝ) (o : Site) (D : Finset Site)
    (v : Site → Point 2) : Prop :=
  ∃ (J : Finset Site) (u : Site → Site → Point 2),
    (J.card:ℝ) ≤ C*M^3 ∧ Packed J s C ∧
    (∀ x ∈ J, (latticeRadius (x-o):ℝ) ≤ (M+1)*s) ∧
    (∀ i ∈ D, ∑ x ∈ J, u x i = v i) ∧
    (∀ x ∈ J, ∀ i d, |u x i d| ≤ H*B*((latticeRadius (x-o):ℝ)+s)) ∧
    (∀ x ∈ J, ∀ i j d, |u x i d-u x j d| ≤
      H*B*((latticeRadius (x-o):ℝ)/s+1)*latticeRadius (i-j)) ∧
    (∀ x ∈ J, ∀ i, l*s/2 ≤ (latticeRadius (i-x):ℝ) → u x i=0)

variable {l B : ℝ} {w s : ℕ} {o : Site} {v : Site → Point 2}

private theorem size_at (hl' : l ≤ 1) (hw : 0 < (w:ℝ)) (h₂ : 4*(w:ℝ) ≤ l*s)
    (hb : 0 ≤ B) (hu : ∀ d, |v o d| ≤ B*s)
    (hv : ∀ i j d, |v i d-v j d| ≤ 3*B*latticeRadius (i-j))
    (x i : Site) (hi : weight w x i ≠ 0) (d : Fin 3) :
    |v i d| ≤ 4*B*((latticeRadius (x-o):ℝ)+s) := by
  have h : (latticeRadius (i-x):ℝ) < w := lt_of_not_ge (fun ha => hi (weight_zero hw x i ha))
  have ht : (latticeRadius (i-o):ℝ) ≤ (latticeRadius (i-x):ℝ) + latticeRadius (x-o) := by
    exact_mod_cast radius_triangle i x o
  have hd : (latticeRadius (i-o):ℝ) ≤ (latticeRadius (x-o):ℝ) + s := by
    linarith [mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg (α := ℝ) s)]
  have ha := abs_add_le (v i d - v o d) (v o d)
  rw [sub_add_cancel] at ha
  refine ha.trans
    ((add_le_add (hv i o d) (hu d)).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hd hb,
    mul_nonneg hb (Nat.cast_nonneg (α := ℝ) (latticeRadius (x-o)))]

private theorem dif_at (hl : 0 < l) (hl' : l ≤ 1) (hs : 0 < (s:ℝ))
    (hw : 0 < (w:ℝ)) (h₁ : l*s ≤ 8*(w:ℝ)) (h₂ : 4*(w:ℝ) ≤ l*s)
    (hb : 0 ≤ B) (hu : ∀ d, |v o d| ≤ B*s)
    (hv : ∀ i j d, |v i d-v j d| ≤ 3*B*latticeRadius (i-j))
    (x i j : Site) (d : Fin 3) :
    |weight w x i * v i d-weight w x j * v j d| ≤
      ((1+24/l)*4)*B*((latticeRadius (x-o):ℝ)/s+1)*latticeRadius (i-j) := by
  let L := 4*B*((latticeRadius (x-o):ℝ)/s+1)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hsize (a : Site) (ha : weight w x a ≠ 0) : |v a d| ≤ L*s := by
    refine (size_at hl' hw h₂ hb hu hv x a ha d).trans_eq ?_
    dsimp [L]
    field_simp
  have hd : |v i d-v j d| ≤ L*latticeRadius (i-j) := by
    refine (hv i j d).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hn : 0 ≤ B*((latticeRadius (x-o):ℝ)/s) := by positivity
    dsimp [L]
    linarith
  refine (localized_difference (weight_nonneg ..) (weight_le hw x j)
    (mul_nonneg hL (Nat.cast_nonneg _)) (hsize i) (hsize j) (fun _ _ => hd)).trans ?_
  exact (difference_cost hl hL hw h₁ x i j).trans_eq (by dsimp [L]; ring)

/-- The factor three allows a matrix whose entries are bounded by B. -/
theorem centered (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ o : Site, ∀ D : Finset Site, (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
      ∀ B : ℝ, 0 ≤ B → ∀ v : Site → Point 2, (∀ d, |v o d| ≤ B*s) →
      (∀ i j d, |v i d-v j d| ≤ 3*B*latticeRadius (i-j)) → Pieces l H C B s M o D v := by
  refine ⟨(1+24/l)*4,8*(32/l+1)^3,by positivity,by positivity,?_⟩
  filter_upwards [mesh hl, eventually_gt_atTop 0] with s h hs
  obtain ⟨w,hw,h₁,h₂⟩ := h
  intro M hM o D hD B hb v hu hv
  obtain ⟨J,hcard,hp,hx,hsum⟩ := packed_grid hl hl' hM hw h₁ h₂ o D hD
  refine ⟨J, fun x i => weight w x i • v i, hcard, ?_, hx, ?_, ?_, ?_, ?_⟩
  · intro p P hP
    refine (hp p P hP).trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans hP) _))
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · intro i hi
    rw [← Finset.sum_smul, hsum i hi, one_smul]
  · intro x _ i d
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (weight_nonneg ..)]
    by_cases hi : weight w x i = 0
    · rw [hi, zero_mul]
      positivity
    refine (mul_le_of_le_one_left (abs_nonneg _) (weight_le hw x i)).trans
      ((size_at hl' hw h₂ hb hu hv x i hi d).trans ?_)
    rw [mul_assoc (1+24/l) 4 B, mul_assoc (1+24/l)]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity))
  · intro x _ i j d
    exact dif_at hl hl' (by exact_mod_cast hs) hw h₁ h₂ hb hu hv x i j d
  · intro x _ i hi
    simp only [weight_zero hw x i (by linarith), zero_smul]

theorem affine (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H C : ℝ, 0 < H ∧ 0 < C ∧ ∀ᶠ s : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      ∀ o : Site, ∀ D : Finset Site, (∀ i ∈ D, (latticeRadius (i-o):ℝ) ≤ M*s) →
      ∀ B : ℝ, 0 ≤ B → ∀ A : Tensor, (∀ d k, |A d k| ≤ B) →
      Pieces l H C B s M o D (velocity A o) := by
  obtain ⟨H,C,hH,hC,h⟩ := centered l hl hl'
  refine ⟨H,C,hH,hC,?_⟩
  filter_upwards [h] with s hs
  intro M hM o D hD B hb A hB
  refine hs M hM o D hD B hb _ ?_ (velocity_lipschitz hB o)
  intro d
  refine (velocity_bound hB o o d).trans ?_
  rw [sub_self, latticeRadius_eq_zero.mpr rfl, Nat.cast_zero, mul_zero]
  positivity

end StressTensor.Affine.Partition
end
