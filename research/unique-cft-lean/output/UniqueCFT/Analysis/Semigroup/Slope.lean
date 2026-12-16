module

public import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A self-adjoint contraction semigroup is locally Lipschitz in
operator norm on the positive axis. Equal-step differences of the
quadratic form decrease, so the cost of one step is controlled by all
the preceding steps together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SymmetricSemigroup

open scoped RealInnerProductSpace

private theorem scalar_slope {q : ℝ → ℝ} {M t h : ℝ} (ht : 0 < t) (hh : 0 < h)
    (hb : ∀ x, 0 ≤ x → q x ∈ Set.Icc 0 M)
    (hp : 0 ≤ q t - q (t+h))
    (hd : ∀ x, 0 ≤ x → q (x+h) - q (x+h+h) ≤ q x - q (x+h)) :
    q t - q (t+h) ≤ h/t*M := by
  have aux (s : ℝ) (hs : 0 ≤ s) (n : ℕ) :
      ((n:ℝ)+1) * (q (s+n*h) - q (s+n*h+h)) ≤ q s - q (s+n*h+h) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul (n:ℝ) 1,one_mul,← add_assoc s]
      have hm := hd (s+n*h) (by positivity)
      linarith only [ih, mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)+1 by positivity)]
  let n := ⌊t/h⌋₊
  have hn : (n:ℝ) * h ≤ t := (le_div_iff₀ hh).mp (Nat.floor_le (by positivity))
  have hu : t ≤ ((n:ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t/h)) |>.le
  have h₁ := aux (t-n*h) (sub_nonneg.mpr hn) n
  rw [sub_add_cancel] at h₁
  have h₂ : ((n:ℝ)+1) * (q t - q (t+h)) ≤ M :=
    h₁.trans ((sub_le_self _ (hb _ (by positivity)).1).trans (hb _ (sub_nonneg.mpr hn)).2)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_right hu hp,mul_le_mul_of_nonneg_left h₂ hh.le]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : ℝ → H →L[ℝ] H} {s t h : ℝ}

structure Laws (T : ℝ → H →L[ℝ] H) : Prop where
  add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T (s+t) = T s * T t
  symmetric : ∀ t : ℝ, 0 ≤ t → ∀ x y, ⟪T t x,y⟫ = ⟪x,T t y⟫
  contract : ∀ t : ℝ, 0 ≤ t → ‖T t‖ ≤ 1

namespace Laws

variable (d : Laws T)

include d

theorem paired (hs : 0 ≤ s) (ht : 0 ≤ t) (x : H) :
    ⟪T (s+t) x,x⟫ = ⟪T t x,T s x⟫ := by
  rw [d.add hs ht]
  exact d.symmetric s hs _ _

theorem square (ht : 0 ≤ t) (x : H) : ⟪T t x,x⟫ = ‖T (t/2) x‖^2 := by
  have h := d.paired (div_nonneg ht zero_le_two) (div_nonneg ht zero_le_two) x
  rwa [add_halves,real_inner_self_eq_norm_sq] at h

theorem contract_apply (ht : 0 ≤ t) (x : H) : ‖T t x‖ ≤ ‖x‖ :=
  ((T t).le_of_opNorm_le (d.contract _ ht) x).trans_eq (one_mul _)

theorem decreasing (ht : 0 ≤ t) (hh : 0 ≤ h) (x : H) :
    0 ≤ ⟪T t x,x⟫ - ⟪T (t+h) x,x⟫ := by
  rw [sub_nonneg,d.square ht,d.square (add_nonneg ht hh),
    show (t+h)/2 = h/2 + t/2 by ring,d.add (div_nonneg hh zero_le_two) (div_nonneg ht zero_le_two)]
  exact pow_le_pow_left₀ (norm_nonneg _) (d.contract_apply (div_nonneg hh zero_le_two) _) 2

theorem successive (ht : 0 ≤ t) (hh : 0 ≤ h) (x : H) :
    ⟪T (t+h) x,x⟫ - ⟪T (t+h+h) x,x⟫ ≤ ⟪T t x,x⟫ - ⟪T (t+h) x,x⟫ := by
  have hm := sq_nonneg ‖T (t/2) x - T (t/2+h) x‖
  have hp := div_nonneg ht zero_le_two
  rw [norm_sub_sq_real,← d.paired (add_nonneg hp hh) hp,
    show t/2+h+t/2 = t+h by ring,← d.square ht,
    show t/2+h = (t+h+h)/2 by ring,← d.square (add_nonneg (add_nonneg ht hh) hh)] at hm
  linarith only [hm]

theorem norm_step (ht : 0 < t) (hh : 0 < h) : ‖T t - T (t+h)‖ ≤ h/t := by
  have hs : (T t - T (t+h)).IsSymmetric := by
    intro x y
    change ⟪(T t - T (t+h)) x,y⟫ = ⟪x,(T t - T (t+h)) y⟫
    rw [sub_apply,sub_apply,inner_sub_left,
      inner_sub_right,d.symmetric t ht.le,d.symmetric (t+h) (by positivity)]
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient _ hs]
  apply ciSup_le
  intro x
  by_cases hz : x = 0
  · subst x
    simp only [ContinuousLinearMap.rayleighQuotient_apply_zero,abs_zero]
    positivity
  have hb (s : ℝ) (hs : 0 ≤ s) : ⟪T s x,x⟫ ∈ Set.Icc (0:ℝ) (‖x‖^2) := by
    rw [d.square hs]
    exact ⟨sq_nonneg _,pow_le_pow_left₀ (norm_nonneg _) (d.contract_apply (div_nonneg hs zero_le_two) x) 2⟩
  have hp := d.decreasing ht.le hh.le x
  change |⟪(T t - T (t+h)) x,x⟫ / ‖x‖ ^ 2| ≤ _
  rw [sub_apply,inner_sub_left,abs_div,abs_sq,abs_of_nonneg hp,
    div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz))]
  exact scalar_slope (q := fun x' => ⟪T x' x,x⟫) ht hh hb hp
    (fun _ hu => d.successive hu hh.le x)

end Laws
end UniqueCFT.SymmetricSemigroup
end
