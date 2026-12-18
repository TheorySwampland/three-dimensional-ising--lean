module

public import StressTensor.Ward.Quadratic.Support
public import StressTensor.Affine.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A coordinate clamp supplies a globally Lipschitz representative of
the actual Taylor velocities on the finite observation domain. We clamp
on the larger box to retain the last row of occupied cell centers. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Quadratic

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

open StressTensor.Affine.Locality (Smooth)
open StressTensor.Contact (physicalBox)

def clamp (n : ℕ) (i : Site) : Site := fun d => max (-(n : ℤ)) (min (n : ℤ) (i d))

private theorem coord (i : Site) (d : Fin 3) : (i d).natAbs ≤ latticeRadius i :=
  Finset.le_sup (f := fun d => (i d).natAbs) (Finset.mem_univ d)

theorem clamp_mem (n : ℕ) (i : Site) : clamp n i ∈ box n := by
  refine mem_box_iff_latticeRadius_le.mpr (Finset.sup_le fun d _ => ?_)
  change (max (-(n : ℤ)) (min (n : ℤ) (i d))).natAbs ≤ n
  omega

theorem clamp_eq {n : ℕ} {i : Site} (hi : i ∈ box n) : clamp n i = i := by
  funext d
  have h := (coord i d).trans (mem_box_iff_latticeRadius_le.mp hi)
  unfold clamp
  omega

theorem clamp_lip (n : ℕ) (i j : Site) :
    latticeRadius (clamp n i - clamp n j) ≤ latticeRadius (i - j) := by
  refine Finset.sup_le fun d _ => le_trans ?_ (coord (i-j) d)
  simp only [Pi.sub_apply, clamp]
  omega

theorem clamp_outside {r : ℝ} {n : ℕ} {i : Site}
    (hr : r < n) (hi : r < latticeRadius i) :
    r < latticeRadius (clamp n i) := by
  by_contra! h
  have hn : latticeRadius (clamp n i) < n := by exact_mod_cast h.trans_lt hr
  have he : clamp n i = i := by
    funext d
    have hc := (coord (clamp n i) d).trans_lt hn
    unfold clamp at hc ⊢
    omega
  exact hi.not_ge (he ▸ h)

def extend (R a : ℝ) (U : Variation) : Variation :=
  (U.1 ∘ clamp ⌊2*R/a⌋₊, U.2 ∘ clamp ⌊2*R/a⌋₊)

variable {R a C : ℝ} {o i : Site} {n s : ℕ} {U : Variation}

theorem extend_on (hR : 0 < R) (ha : 0 < a) (U : Variation)
    (hi : i ∈ physicalBox R a) :
    (extend R a U).1 i = U.1 i ∧ (extend R a U).2 i = U.2 i := by
  have hv : i ∈ physicalBox (2*R) a := mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp hi).trans (Nat.floor_mono
      (div_le_div_of_nonneg_right (by linarith) ha.le)))
  simp only [extend, Function.comp_apply, clamp_eq hv, and_self]

theorem in_physical {R : ℝ} (hR : 0 < R) (ha : 0 < a) (hi : i ∈ physicalBox R a) :
    (latticeRadius i : ℝ) ≤ R / a :=
  (Nat.cast_le.mpr (mem_box_iff_latticeRadius_le.mp hi)).trans (Nat.floor_le (by positivity))

theorem in_physical_norm {R : ℝ} (hR : 0 < R) (ha : 0 < a) (hi : i ∈ physicalBox R a) :
    ‖latticePoint a i‖ ≤ R := by
  rw [physical_norm ha]
  exact (le_div_iff₀' ha).mp (in_physical hR ha hi)

theorem extend_smooth (hR : 0 < R) (ha : 0 < a) (hC : 0 ≤ C)
    (ho : o ∈ physicalBox (2*R) a) (h : OrderBound n C a o U)
    (hd : SlopeBound n C a o U) :
    Smooth o s (1 + C * (4 * R)^n) (extend R a U).1 (extend R a U).2 := by
  have hR' : 0 < 2*R := by positivity
  have hc : 0 ≤ C * (4 * R)^n := by positivity
  have hh (i : Site) : ‖offset a o (clamp ⌊2*R/a⌋₊ i)‖ ≤ 4*R :=
    (norm_sub_le _ _).trans (by
      linarith [in_physical_norm hR' ha (clamp_mem ⌊2*R/a⌋₊ i), in_physical_norm hR' ha ho])
  refine ⟨fun d => ?_, fun i j d => ?_, fun i => ?_⟩
  · simp only [extend, Function.comp_apply, clamp_eq ho]
    have h₀ := h.1 o d
    simp only [offset, sub_self, norm_zero, pow_succ, mul_zero, zero_div] at h₀
    exact h₀.trans (by positivity)
  · refine (hd (clamp ⌊2*R/a⌋₊ i) (clamp ⌊2*R/a⌋₊ j) d).trans ?_
    have hm := max_le (hh i) (hh j)
    have hl := Nat.cast_le (α := ℝ) |>.mpr (clamp_lip ⌊2*R/a⌋₊ i j)
    exact mul_le_mul ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm n)
      hC).trans (by linarith)) hl (Nat.cast_nonneg _) (by positivity)
  refine (h.2 (clamp ⌊2*R/a⌋₊ i)).trans ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hh i) n) hC).trans
    (le_add_of_nonneg_left zero_le_one)

theorem extend_far {V : ℝ → Site → Variation} (hV : Remote R V)
    (hR : 0 < R) (ha : 0 < a) (hL : 1 ≤ R / a) (ho : R / a / 2 ≤ latticeRadius o) :
    ∀ i, R / a / 4 < latticeRadius i →
      (extend R a (V a o)).1 i = 0 ∧ (extend R a (V a o)).2 i = 0 := by
  intro i hi
  have hn : R / a / 4 < (⌊2*R/a⌋₊ : ℝ) := by
    rw [mul_div_assoc]
    linarith [Nat.lt_floor_add_one (2 * (R / a))]
  have h₁ := clamp_outside hn hi
  have h₂ (x : Site) (hx : R / a / 4 ≤ latticeRadius x) : R / 16 < ‖latticePoint a x‖ := by
    rw [physical_norm ha]
    have he := mul_le_mul_of_nonneg_left hx ha.le
    rw [← mul_div_assoc, mul_div_cancel₀ _ ha.ne'] at he
    linarith
  exact hV a ha o (h₂ _ (by linarith)) _ (h₂ _ h₁.le)

end StressTensor.Ward.Quadratic
end
