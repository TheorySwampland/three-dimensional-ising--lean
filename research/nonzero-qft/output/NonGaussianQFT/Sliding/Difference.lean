module

public import NonGaussianQFT.Sliding.Pairing

/-! Discrete derivative estimates for bounded reflection-positive sequences. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding

/-- Forward drop of a sequence. -/
def dec (a : ℕ → ℝ) (n : ℕ) : ℝ := a n - a (n + 1)

theorem dec_antitone {a : ℕ → ℝ} (h : ∀ n, 0 ≤ dec (dec a) n) : Antitone (dec a) :=
  antitone_nat_of_succ_le fun n => sub_nonneg.mp (h n)

/-- Convexity and an upper bound force a one-sided discrete sequence to decrease. -/
theorem antitone_of_convex_bounded {a : ℕ → ℝ} {A : ℝ}
    (hb : ∀ n, a n ≤ A) (h : ∀ n, 0 ≤ dec (dec a) n) : Antitone a := by
  apply antitone_nat_of_succ_le
  intro n
  by_contra! hne
  let d := a (n + 1) - a n
  have hd : 0 < d := sub_pos.mpr hne
  have hg (k : ℕ) : a n + (k : ℝ) * d ≤ a (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hm := dec_antitone h (Nat.le_add_right n k)
      unfold dec at hm
      rw [← Nat.add_assoc, Nat.cast_succ]
      dsimp only [d] at ih ⊢
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt ((A - a n) / d)
  have he := (div_lt_iff₀ hd).mp hk
  linarith [hg k, hb (n + k)]

/-- The drop at the far end of a convex interval is at most its average drop. -/
theorem interval_drop {a : ℕ → ℝ} (h : Antitone (dec a)) (m k : ℕ) :
    (k : ℝ) * dec a (m + k) ≤ a m - a (m + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hm := h (Nat.le_succ (m + k))
    have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) k)
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [hm, hmul, ih, show dec a (m + k) = a (m + k) - a (m + k + 1) from rfl]

/-- Two applications of the preceding estimate convert fourth-order positivity into
inverse-square decay of second differences. -/
theorem second_drop_bound {a : ℕ → ℝ} {A : ℝ}
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ A)
    (h₂ : ∀ n, 0 ≤ dec (dec a) n)
    (h₄ : ∀ n, 0 ≤ dec (dec (dec (dec a))) n) (k : ℕ) :
    (k : ℝ)^2 * dec (dec a) (2*k) ≤ A := by
  have ham := antitone_of_convex_bounded hb h₂
  have hdec (n : ℕ) : 0 ≤ dec a n := sub_nonneg.mpr (ham n.le_succ)
  have hb₂ (n : ℕ) : dec (dec a) n ≤ A :=
    (sub_le_self _ (hdec (n+1))).trans ((sub_le_self _ (ha (n+1))).trans (hb n))
  have hdm := antitone_of_convex_bounded hb₂ h₄
  have hfirst := interval_drop (dec_antitone h₂) 0 k
  rw [zero_add] at hfirst
  have hsecond := (interval_drop (a := dec a) hdm k k).trans (sub_le_self _ (hdec _))
  rw [two_mul, sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hsecond (Nat.cast_nonneg k)).trans
    (hfirst.trans ((sub_le_self _ (ha k)).trans (hb 0)))

/-- A rightward average bounds the initial drop if its variation per step is small. -/
theorem forward_drop_bound {a : ℕ → ℝ} {B : ℝ} {k : ℕ} (hk : 0 < k)
    (ha : ∀ n, 0 ≤ a n) (hb : a 0 ≤ B)
    (h₂ : ∀ n, (k : ℝ)^2 * dec (dec a) n ≤ B) :
    (k : ℝ) * dec a 0 ≤ 2 * B := by
  have hb0 := (ha 0).trans hb
  have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hdiff (n : ℕ) : (k : ℝ)^2 * (dec a 0 - dec a n) ≤ (n : ℝ) * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      have h := h₂ n
      change (k : ℝ)^2 * (dec a n - dec a (n+1)) ≤ B at h
      linarith
  have hstep (n : ℕ) (hn : n < k) : (k : ℝ) * dec a 0 ≤ (k : ℝ) * dec a n + B := by
    have hh := (hdiff n).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn.le) hb0)
    apply le_of_mul_le_mul_left _ hk0
    linarith
  have hi (n : ℕ) (hn : n ≤ k) :
      (n : ℝ) * ((k : ℝ) * dec a 0) ≤ (k : ℝ) * (a 0 - a n) + n * B := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hstep n hn
      change (k : ℝ) * dec a 0 ≤ (k : ℝ) * (a n - a (n+1)) + B at hh
      rw [Nat.cast_succ]
      linarith only [hh, ih (by omega)]
  apply le_of_mul_le_mul_left _ hk0
  linarith only [hi k le_rfl, mul_le_mul_of_nonneg_left hb hk0.le, mul_nonneg hk0.le (ha k)]

/-- A bound on the second difference propagates a one-sided initial derivative. -/
theorem propagate_drop {a : ℕ → ℝ} {B : ℝ} (h₀ : dec a 0 ≤ B)
    (k : ℕ) (h₂ : ∀ n, n < k → -dec (dec a) n ≤ B) :
    dec a k ≤ ((k : ℝ) + 1) * B := by
  induction k with
  | zero => simpa
  | succ k ih =>
    have h := h₂ k (Nat.lt_succ_self _)
    change -(dec a k - dec a (k + 1)) ≤ B at h
    rw [Nat.cast_succ]
    linarith only [h, ih (fun n hn => h₂ n (by omega))]

/-- A two-step difference of the observable at reflection depth `n`. -/
def diff {m : LatticeMirror} (A : ℕ → Observable m) (n : ℕ) :=
  (A n).sub (A (n + 2))

/-- Differencing the observable on each side gives a second drop of its pairing. -/
theorem pair_diff {m : LatticeMirror} {ν : CriticalState} {a : ℕ → ℝ}
    {A B : ℕ → Observable m}
    (h : ∀ i j n : ℕ, i+j = 2*n → Observable.pair ν (A i) (B j) = a n)
    (i j n : ℕ) (he : i+j = 2*n) :
    Observable.pair ν (diff A i) (diff B j) = dec (dec a) n := by
  unfold diff
  rw [Observable.pair_sub_left, Observable.pair_sub_right ν (A i) (B j) (B (j+2)),
    Observable.pair_sub_right ν (A (i+2)) (B j) (B (j+2)), h i j n he,
    h i (j+2) (n+1) (by omega), h (i+2) j (n+1) (by omega),
    h (i+2) (j+2) (n+1+1) (by omega)]
  rfl

/-- The second and fourth drops are squared reflection norms. -/
theorem reflected_drops {m : LatticeMirror} {ν : CriticalState} {a : ℕ → ℝ}
    {A : ℕ → Observable m}
    (h : ∀ i j n : ℕ, i+j = 2*n → Observable.pair ν (A i) (A j) = a n) :
    (∀ n, 0 ≤ dec (dec a) n) ∧ (∀ n, 0 ≤ dec (dec (dec (dec a))) n) := by
  constructor
  · intro n
    rw [← pair_diff h n n n (by omega)]
    exact Observable.pair_nonneg _ _
  · intro n
    rw [← pair_diff (pair_diff h) n n n (by omega)]
    exact Observable.pair_nonneg _ _

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
end
