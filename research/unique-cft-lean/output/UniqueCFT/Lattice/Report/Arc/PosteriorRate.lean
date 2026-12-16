module

public import UniqueCFT.Lattice.Report.Arc.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Scalar control of a single finite-volume increment. The
auxiliary averaging box has radius proportional to the observation
box, with a proportion fixed before selecting any decay exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null Radial
open scoped Classical

variable {Y : Type} {M K n : ℕ} {F G : Row Y}

abbrev Error (Y : Type) :=
  ℕ → (Site → Y) → (Site → Y) → (Site → Y) → ((Site → Y) → ℝ) → ℝ

def negligible (M : ℕ) (u : Error Y) : Prop :=
  ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j m : ℕ, M*(m+1) ≤ j →
    ∀ (x e e' : Site → Y) (f : (Site → Y) → ℝ), Reads (box m) f →
      (∀ y, |f y| ≤ 1) → (1+(j:ℝ))^p * |u j x e e' f| ≤ C

def growth (F : Row Y) : Prop :=
  ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x e f, (∀ y, |f y| ≤ 1) →
    |F j x e f| ≤ C*(1+(j:ℝ))^d

def diff (F : Row Y) (j : ℕ) (x e e' : Site → Y) :=
  F (j+1) x e - F j x e'

def stepError (F : Row Y) : Error Y := fun j x e e' f => diff F j x e e' f

def transfer (K : ℕ) (F G : Row Y) : Error Y := fun j x e e' f =>
  diff F j x e e' (fun v => G (j/K) x v f)

theorem negligible.add {u v : Error Y} (hu : negligible M u) (hv : negligible M v) :
    negligible M (u+v) := by
  intro p
  obtain ⟨C,hC,hc⟩ := hu p
  obtain ⟨D,hD,hd⟩ := hv p
  refine ⟨C+D,add_nonneg hC hD,fun j m hj x e e' f hf hb => ?_⟩
  simp only [Pi.add_apply]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)).trans ?_
  rw [mul_add]
  exact add_le_add (hc j m hj x e e' f hf hb) (hd j m hj x e e' f hf hb)

theorem negligible.sum {ι : Type} (s : Finset ι) {u : ι → Error Y}
    (hu : ∀ i, negligible M (u i)) : negligible M (∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => ⟨0,le_rfl,fun _ _ _ _ _ _ _ _ _ => by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hu i).add ih

theorem scaled_jump {F : ((Site → Y) → ℝ) →ₗ[ℝ] ℝ} {d C : ℝ}
    (hd : 0 < d) (h : ∀ f, (∀ y, |f y| ≤ 1) → |F f| ≤ C)
    {g : (Site → Y) → ℝ} (hg : ∀ y, |g y| ≤ d) :
    |F g| ≤ d*C := by
  have h' := h (d⁻¹ • g) (fun y => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd,mul_one]
    exact hg y)
  rwa [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd] at h'

theorem growth.diff_bound (h : growth F) :
    ∃ d : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j x e e' f, (∀ y, |f y| ≤ 1) →
      |diff F j x e e' f| ≤ C*(1+(j:ℝ))^d := by
  obtain ⟨d,C,hC,hc⟩ := h
  refine ⟨d,C*2^d+C,by positivity,fun j x e e' f hb => ?_⟩
  have hh : 1+((j+1 : ℕ):ℝ) ≤ 2*(1+(j:ℝ)) := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) j]
  refine (abs_sub _ _).trans ((add_le_add (hc (j+1) x e f hb) (hc j x e' f hb)).trans ?_)
  rw [add_mul,mul_assoc C,← mul_pow]
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _) hC) le_rfl

theorem scale_div (K j : ℕ) :
    1+(j:ℝ) ≤ (K:ℝ)*(1+(↑(j/K):ℝ)) ∨ K = 0 := by
  rcases K.eq_zero_or_pos with h|h
  · exact .inr h
  refine Or.inl ?_
  have hl := Nat.mod_lt j h
  have he := Nat.mod_add_div j K
  have ht : 1+j ≤ K*(1+j/K) := by rw [Nat.mul_add,Nat.mul_one]; omega
  exact_mod_cast ht

theorem large_inner {j m : ℕ} (hK : 0 < K) (hj : K*64*(m+1) ≤ j) :
    64*(m+1) ≤ j/K := (Nat.le_div_iff_mul_le hK).mpr (by
      rw [Nat.mul_comm _ K,← Nat.mul_assoc]; exact hj)

theorem negligible.lift_error {u : Error Y} (hK : 0 < K)
    (hF : growth F) (h : ∀ p : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k m : ℕ, 64*(m+1) ≤ k →
      ∀ (x v : Site → Y) (f : (Site → Y) → ℝ), Reads (box m) f →
        (∀ y, |f y| ≤ 1) → (1+(k:ℝ))^p * |G k x v f| ≤ C)
    (he : ∀ j x e e' f, u j x e e' f = transfer K F G j x e e' f) :
    negligible (K*64) u := by
  obtain ⟨d,D,hD,hd⟩ := hF.diff_bound
  intro p
  obtain ⟨C,hC,hc⟩ := h (p+d)
  refine ⟨(K:ℝ)^(p+d)*(C+1)*D,by positivity,fun j m hj x e e' f hf hb => ?_⟩
  let k := j/K
  have hg (v : Site → Y) : |G k x v f| ≤ (C+1)/(1+(k:ℝ))^(p+d) :=
    (le_div_iff₀' (by positivity)).mpr ((hc k m (large_inner hK hj)
      x v f hf hb).trans (le_add_of_nonneg_right zero_le_one))
  rw [he,transfer]
  refine (mul_le_mul_of_nonneg_left (scaled_jump (by positivity) (hd j x e e') hg)
    (by positivity)).trans ?_
  have hm : (1+(j:ℝ))^(p+d) ≤ (K:ℝ)^(p+d)*(1+(k:ℝ))^(p+d) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) ((scale_div K j).resolve_right hK.ne') _
  calc
    _ = (1+(j:ℝ))^(p+d) * ((C+1)/(1+(k:ℝ))^(p+d)) * D := by rw [pow_add]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm (by positivity)) hD).trans_eq (by
        rw [mul_assoc ((K:ℝ)^(p+d)),mul_div_cancel₀ _ (by positivity)])

end UniqueCFT.Report.Arc.Posterior
end

