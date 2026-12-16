module

public import UniqueCFT.Lattice.Report.Arc.Wide.Bulk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the displacement is comparable to the diameter one can
instead resample near the origin. The polynomial growth of the
finite posterior is absorbed by increasing the decay exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Wide

open QFTModel.Ising3D Null
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical

variable {Y : Type} {n M j k : ℕ} {F : Row Y}

def Exclusion (F : Row Y) (n : ℕ) (a : Y) (x e : Site → Y) : Prop :=
  ∃ d : ℕ, ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, m ≤ j →
    ∀ f, (∀ y, |f y| ≤ 1) →
    (∀ y z, (∀ i ∉ box (Posterior.size n m), y i = z i) → f y = f z) →
      length m^p * |F j x e f - F j (Function.update x 0 a) e f| ≤ C * length j^d

theorem edge_length (h : j < 2*M*(n*k+1)) :
    length j ≤ (8*(M:ℝ)*(1+n)) * length (k/4) := by
  have ha : 1+j ≤ 2*M*(n*k+1) := by omega
  have hb : n*k+1 ≤ (1+n)*(1+k) := by nlinarith
  have hc : 1+j ≤ 8*M*(1+n)*(1+k/4) := calc
    _ ≤ 2*M*((1+n)*(1+k)) := ha.trans (Nat.mul_le_mul_left _ hb)
    _ ≤ 2*M*((1+n)*(4*(1+k/4))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  unfold length
  exact_mod_cast hc

theorem edge_size (hn : 0 < n) (hk : 0 < k) :
    Posterior.size n (k/4) + k/4 < n*k := by
  have h₁ : 2*(k/4)+1 ≤ k := by omega
  have h₂ := Nat.mul_le_mul_left n h₁
  have h₃ := Nat.le_mul_of_pos_left (k/4) hn
  rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm n 2,Nat.mul_assoc] at h₂
  unfold Posterior.size
  omega

theorem edge_swap {a : Y} {x e : Site → Y} (h : Exclusion F n a x e) (hn : 0 < n)
    (M : ℕ) (f : ↥(localized Y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (i : Site), 0 < latticeRadius i →
      latticeRadius i ≤ j+2 → j < 2*M*(n*latticeRadius i+1) →
      length j^5 * |F j x e (clipped a f (latticeRadius i/4) (n • i)).val -
        F j (Function.update x 0 a) e (clipped a f (latticeRadius i/4) (n • i)).val| ≤ K := by
  obtain ⟨d,h⟩ := h
  obtain ⟨C,hC,h⟩ := h (d+5)
  let B := Null.gauge 0 f + 1
  have hp : 0 < B := add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos
  refine ⟨(8*(M:ℝ)*(1+n))^(d+5) * (B*C),by positivity,?_⟩
  intro j i hi hk hj
  let m := latticeRadius i / 4
  let g := (clipped a f m (n • i)).val
  have hs : Posterior.size n m + m < latticeRadius (n • i) := by
    rw [Seam.radius_mul]
    exact edge_size hn hi
  have hx := h j m (by unfold m; omega) (B⁻¹ • g) (fun y => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact clipped_bound a f _ _ y)
    (fun y z hy => congrArg (B⁻¹ * ·) (clipped_outside a f _ hs y z hy))
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,←mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hp),
    mul_left_comm,inv_mul_le_iff₀ hp,←mul_assoc] at hx
  exact absorb (abs_nonneg _) (edge_length hj) hx

theorem edge_origin (hg : Posterior.growth F) (M : ℕ) (f : ↥(localized Y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ, j ≤ 2*M → ∀ (x e : Site → Y), ∀ i : Site,
      |F j x e (shiftMap Y i f).val| ≤ K := by
  obtain ⟨d,C,hC,h⟩ := hg
  have hf : 0 < Null.gauge 0 f + 1 := add_pos_of_nonneg_of_pos (apply_nonneg _ _) one_pos
  have ht := length_pos (2*M)
  refine ⟨(Null.gauge 0 f+1)*(C*length (2*M)^d),by positivity,?_⟩
  intro j hj x e i
  refine (Posterior.scaled_jump hf (h j x e)
    (g := (shiftMap Y i f).val) (fun y => (gauge_point 0 f _).trans
      (le_add_of_nonneg_right zero_le_one))).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (length_pos _).le (length_mono hj) _) hC) hf.le

theorem edge {a : Y} {x e : Site → Y} (h : Exclusion F n a x e)
    (hg : Posterior.growth F) (hn : 0 < n) (M : ℕ) (f : ↥(localized Y)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (i : Site),
      latticeRadius i ≤ j+2 → j < 2*M*(n*latticeRadius i+1) →
      length (latticeRadius i)^5 * |F j x e (shiftMap Y (n • i) f).val -
        F j (Function.update x 0 a) e (shiftMap Y (n • i) f).val| ≤ K := by
  obtain ⟨C,hC,hc⟩ := edge_origin hg M f
  obtain ⟨D,hD,hd⟩ := edge_swap h hn M f
  obtain ⟨K,hK,hk⟩ := clip_cost a f hg (show 0 ≤ 8*(M:ℝ)*(1+n) by positivity)
  refine ⟨2*C+3^5*(2*K+D),by positivity,?_⟩
  intro j i hi hj
  rcases (latticeRadius i).eq_zero_or_pos with he|he
  · rw [he,mul_zero,zero_add,mul_one] at hj
    rw [he,show length 0 = 1 by simp [length],one_pow,one_mul]
    exact (abs_sub _ _).trans ((add_le_add (hc _ hj.le _ _ _) (hc _ hj.le _ _ _)).trans
      (by linarith only [hD,hK]))
  have hx (z : Site → Y) := hk j _ (edge_length hj) (n • i) z e
  have hu := pair_reduce (pow_nonneg (length_pos j).le _)
    (hx x) (hx (Function.update x 0 a)) (hd j i he hi hj)
  have ht : length (latticeRadius i) ≤ 3 * length j := by
    unfold length
    have h' : (latticeRadius i : ℝ) ≤ ((j+2:ℕ):ℝ) := Nat.cast_le.mpr hi
    push_cast at h'
    linarith only [h',Nat.cast_nonneg (α := ℝ) j]
  apply le_trans _ (le_add_of_nonneg_left (show 0 ≤ 2*C by positivity))
  apply scaled_weight (length_pos _).le ht
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

end UniqueCFT.Report.Arc.Wide
end
