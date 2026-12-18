module

public import StressTensor.Route.Sign

/-! A single spin flip changes an open orbit from a pure color to the
four-active-color pattern, or conversely. This gives a local degree cost
independent of the support and degree of all outside insertions. -/

@[expose] public section
noncomputable section
namespace StressTensor.Route

open QFTModel.Ising3D

variable {f : Fold} {R : ℕ} {x : Site}

def FreeOrbit (f : Fold) (x : Site) : Prop :=
  x ≠ f.s x ∧ x ≠ f.t x ∧ x ≠ f.s (f.t x)

def Full (f : Fold) (x : Site) (σ : BoxConfig R) : Prop :=
  ∀ c : Color, |Y f R x c σ| = 1 / 2

theorem abs_Y_le (hx : Valid f R x) (c : Color) (σ : BoxConfig R) :
    |Y f R x c σ| ≤ 1 := by
  have b (z : Site) (hz : z ∈ box R) : -1 ≤ localSpin .free σ z ∧ localSpin .free σ z ≤ 1 := by
    rcases local_value σ hz with h | h <;> rw [h] <;> norm_num
  have ha := b x hx.2
  have hb := b _ (f.box_s hx.2)
  have hc := b _ (f.box_t hx.2)
  have hd := b _ (f.box_s (f.box_t hx.2))
  rw [abs_le]
  fin_cases c <;> simp [Y,channel] <;> constructor <;> linarith

set_option maxHeartbeats 800000 in
private theorem two_patterns {a b c d : ℝ}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    (∀ i : Color, |channel a b c d i| = 1/2) ∨
      (∀ i : Color, |channel (-a) b c d i| = 1/2) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    norm_num [Color, Fin.forall_fin_succ, channel]

theorem full_or_flip (hx : Valid f R x) (hu : FreeOrbit f x) (σ : BoxConfig R) :
    Full f x σ ∨ Full f x (flipPerm R {x} σ) := by
  have h := two_patterns (local_value σ hx.2) (local_value σ (f.box_s hx.2))
    (local_value σ (f.box_t hx.2)) (local_value σ (f.box_s (f.box_t hx.2)))
  have h₀ : localSpin .free (flipPerm R {x} σ) x = -localSpin .free σ x := by
    change localSpin .free (flipAt {x} σ) x = _
    cases hv : σ ⟨x,hx.2⟩ <;> simp [localSpin, hx.2, flipAt, hv]
  have h₁ (z : Site) (hz : x ≠ z) :
      localSpin .free (flipPerm R {x} σ) z = localSpin .free σ z := by
    change localSpin .free (flipAt {x} σ) z = _
    simp [localSpin, flipAt, Ne.symm hz]
  simp only [Full, Y, h₀, h₁ _ hu.1, h₁ _ hu.2.1, h₁ _ hu.2.2]
  exact h

theorem abs_monomial_flip (hx : Valid f R x) {σ : BoxConfig R}
    (hf : Full f x (flipPerm R {x} σ)) {w : Word} (hw : Allowed f R w) :
    |monomial f R w σ| ≤ (2 : ℝ) ^ countAt x w * |monomial f R w (flipPerm R {x} σ)| := by
  induction w with
  | nil => simp [countAt]
  | cons p w ih =>
    have hp := hw p List.mem_cons_self
    have hv : Allowed f R w := fun q hq => hw q (List.mem_cons_of_mem _ hq)
    rw [monomial_cons, monomial_cons, abs_mul, abs_mul]
    by_cases h : p.1 = x
    · rw [h, hf p.2, show countAt x (p :: w) = countAt x w + 1 by simp [countAt, h]]
      refine (mul_le_mul (abs_Y_le hx p.2 σ) (ih hv) (abs_nonneg _) zero_le_one).trans_eq ?_
      ring
    rw [Y_flip_other hx hp h (by simp [orbit]) σ p.2,
      show countAt x (p :: w) = countAt x w by simp [countAt, h], mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih hv) (abs_nonneg _)

def Cost (n : ℕ) : ℝ := 32 * (2 : ℝ) ^ n

theorem cost_pos (n : ℕ) : 0 < Cost n := by unfold Cost; positivity

theorem one_le_cost (n : ℕ) : 1 ≤ Cost n :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))

/-- The local cost applies to any nonnegative insertion with a fixed
lower bound on the all-active orbit and invariant under the sign action. -/
structure Floor (f : Fold) (R : ℕ) (x : Site) (S : BoxConfig R → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ S σ
  lower : ∀ σ, Full f x σ → 1 / 16 ≤ S σ
  fixed : ∀ (a : Action f R) σ, S (a.perm σ) = S σ

variable {S F : BoxConfig R → ℝ} {n : ℕ}

private theorem cost_nonnegative (hx : Valid f R x) (hu : FreeOrbit f x)
    (hs : Floor f R x S) {w : Word} (hw : Allowed f R w) (hb : countAt x w ≤ n)
    (hp : ∀ σ, 0 ≤ monomial f R w σ) :
    (∑ σ, monomial f R w σ) ≤ Cost n * (∑ σ, monomial f R w σ * S σ) := by
  let a := flipPerm R {x}
  let V (σ : BoxConfig R) := monomial f R w σ * S σ
  have hv (σ : BoxConfig R) : 0 ≤ V σ := mul_nonneg (hp σ) (hs.nonneg σ)
  have hk (σ : BoxConfig R) : monomial f R w σ ≤
      (16 * 2 ^ n) * (V σ + V (a σ)) := by
    have hb' (τ : BoxConfig R) (hτ : Full f x τ)
        (h : monomial f R w σ ≤ 2 ^ n * monomial f R w τ) :
        monomial f R w σ ≤ (16 * 2 ^ n) * V τ := by
      have hh := mul_le_mul_of_nonneg_left (hs.lower τ hτ) (hp τ)
      calc
        _ ≤ _ := h
        _ = (16 * 2 ^ n) * (monomial f R w τ * (1 / 16)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    rcases full_or_flip hx hu σ with h | h
    · exact (hb' σ h (le_mul_of_one_le_left (hp _) (one_le_pow₀ (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hv _)) (by positivity))
    have hflip := abs_monomial_flip hx h hw
    rw [abs_of_nonneg (hp _), abs_of_nonneg (hp _)] at hflip
    have hu' := hflip.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb) (hp _))
    exact (hb' (a σ) h hu').trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hv _)) (by positivity))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => hk σ)).trans_eq
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Equiv.sum_comp a V]
  unfold V Cost
  ring

theorem Positive.cost (h : Positive f R x n F) (hx : Valid f R x) (hu : FreeOrbit f x)
    (hs : Floor f R x S) : (∑ σ, F σ) ≤ Cost n * (∑ σ, F σ * S σ) := by
  induction h with
  | word w hw b =>
    rcases monomial_dichotomy hw with hp | ⟨a,ha⟩
    · exact cost_nonnegative hx hu hs hw b hp
    have he := Equiv.sum_comp a.perm (monomial f R w)
    have he' := Equiv.sum_comp a.perm (fun σ => monomial f R w σ * S σ)
    simp only [ha, Finset.sum_neg_distrib] at he
    simp only [ha, hs.fixed, neg_mul, Finset.sum_neg_distrib] at he'
    rw [show (∑ σ, monomial f R w σ * S σ) = 0 by linarith only [he'], mul_zero]
    linarith only [he]
  | add _ _ ih ig =>
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
    exact add_le_add ih ig
  | smul ha _ ih =>
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [mul_left_comm (Cost n)]
    exact mul_le_mul_of_nonneg_left ih ha

theorem floor_pair (hx : Valid f R x) (i j : Color) :
    Floor f R x (fun σ => (Y f R x i σ * Y f R x j σ) ^ 2) := by
  refine ⟨fun _ => sq_nonneg _, ?_, ?_⟩
  · intro σ h
    rw [← sq_abs, abs_mul, h i, h j]
    norm_num
  · intro a σ
    rw [mul_pow, mul_pow, a.sq_eq σ x hx, a.sq_eq σ x hx]

theorem floor_single (hx : Valid f R x) (i : Color) :
    Floor f R x (fun σ => Y f R x i σ ^ 2) := by
  refine ⟨fun _ => sq_nonneg _, ?_, fun a σ => a.sq_eq σ x hx i⟩
  intro σ h
  rw [← sq_abs, h i]
  norm_num

end StressTensor.Route
end
