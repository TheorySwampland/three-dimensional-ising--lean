module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From one growing geometric progression to every real radius

A failure of retention at radius t implies failure at every preceding
scale of the same progression. For large t this contradicts a single
known geometric lower bound, even when the two progressions start at
different radii. Thus no extra power is lost to interpolation.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter

/-- A single progression with the improved retention factor. -/
def Growth (a : ℝ → ℝ) (B α : ℝ) : Prop :=
  ∃ (s c : ℝ), 0 < s ∧ 0 < c ∧ ∀ n : ℕ, c * (2*α)^n ≤ a (B^n * s)

/-- One good step is followed by a strictly better one. -/
def Propagates (a : ℝ → ℝ) (B α : ℝ) : Prop :=
  ∀ᶠ t : ℝ in atTop, α * a t ≤ a (B*t) → 2*α * a (B*t) ≤ a (B*(B*t))

variable {a b : ℝ → ℝ} {B α : ℝ}

theorem growth_of_trigger (hB : 1 < B) (ha : 0 < α)
    (h : Propagates a B α)
    (hs : ∃ᶠ t : ℝ in atTop, 0 < a t ∧ α * a t ≤ a (B*t)) : Growth a B α := by
  obtain ⟨R, hp⟩ := eventually_atTop.1 h
  obtain ⟨s, ⟨hpos, hstart⟩, hsR, hs⟩ :=
    (hs.and_eventually ((eventually_ge_atTop R).and (eventually_gt_atTop 0))).exists
  have hsteps (n : ℕ) : 0 < a (B^n*s) ∧ α * a (B^n*s) ≤ a (B*(B^n*s)) := by
    induction n with
    | zero => simpa using And.intro hpos hstart
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      have hn := hp _ (hsR.trans (le_mul_of_one_le_left hs.le (one_le_pow₀ hB.le))) ih.2
      have h₁ := (mul_pos ha ih.1).trans_le ih.2
      exact ⟨h₁, (mul_le_mul_of_nonneg_right (by linarith : α ≤ 2*α) h₁.le).trans hn⟩
  refine ⟨B*s, a (B*s), mul_pos (zero_lt_one.trans hB) hs, by simpa using (hsteps 1).1, ?_⟩
  intro n
  have he (n : ℕ) : B^n * (B*s) = B * (B^n*s) := mul_left_comm _ _ _
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := hp _ (hsR.trans (le_mul_of_one_le_left hs.le (one_le_pow₀ hB.le))) (hsteps n).2
    rw [he] at ih
    rw [pow_succ, pow_succ', mul_assoc, he]
    exact (show a (B*s) * ((2*α)^n * (2*α)) = 2*α * (a (B*s) * (2*α)^n) by ring).trans_le
      ((mul_le_mul_of_nonneg_left ih (by positivity)).trans hn)

private theorem bad_chain (hB : 1 < B) (ha : 0 < α) {s : ℝ} (hs : 0 < s)
    (hpos : ∀ t : ℝ, s ≤ t → 0 ≤ a t)
    (hp : ∀ t : ℝ, s ≤ t → α * a t ≤ a (B*t) → 2*α * a (B*t) ≤ a (B*(B*t)))
    (n : ℕ) (hbad : a (B*(B^n*s)) < α * a (B^n*s)) :
    a (B^n*s) ≤ α^n * a s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc B] at hbad
    have hprev : a (B*(B^n*s)) < α * a (B^n*s) := by
      by_contra! hle
      have hl : s ≤ B^n*s := le_mul_of_one_le_left hs.le (one_le_pow₀ hB.le)
      have hm : s ≤ B*(B^n*s) :=
        hl.trans (le_mul_of_one_le_left (hs.le.trans hl) hB.le)
      have hg := hp _ hl hle
      exact hbad.not_ge ((mul_le_mul_of_nonneg_right (by linarith : α ≤ 2*α)
        (hpos _ hm)).trans hg)
    rw [pow_succ' B, mul_assoc B, pow_succ' α, mul_assoc α]
    exact hprev.le.trans (mul_le_mul_of_nonneg_left (ih hprev) ha.le)

theorem Growth.tail (h : Growth a B α) (hB : 1 < B) (ha : 0 < α) (R : ℝ) :
    ∃ (s c : ℝ), 0 < s ∧ R ≤ s ∧ 0 < c ∧ ∀ n : ℕ, c * (2*α)^n ≤ a (B^n*s) := by
  obtain ⟨s, c, hs, hc, h⟩ := h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R/s) hB
  have hb := zero_lt_one.trans hB
  refine ⟨B^k*s, c * (2*α)^k, by positivity, ((div_lt_iff₀ hs).mp hk).le,
    by positivity, fun n => ?_⟩
  simpa only [pow_add, ← mul_assoc, mul_comm (B^k) (B^n)] using h (k+n)

theorem Growth.compare (h : Growth a B α) (hB : 1 < B) (ha : 0 < α) {d K : ℝ}
    (hd : 0 < d) (hk : 0 < K) (hcmp : ∀ᶠ t : ℝ in atTop, K * a (d*t) ≤ b t) :
    Growth b B α := by
  obtain ⟨R, hr⟩ := eventually_atTop.1 hcmp
  obtain ⟨s, c, hs, hrs, hc, hl⟩ := h.tail hB ha (R*d)
  refine ⟨s/d, K*c, div_pos hs hd, mul_pos hk hc, fun n => ?_⟩
  have hr' : R ≤ s/d := (le_div_iff₀ hd).mpr hrs
  have hi := hr _ (hr'.trans (le_mul_of_one_le_left (div_pos hs hd).le (one_le_pow₀ hB.le (n := n))))
  rw [mul_left_comm d, mul_div_cancel₀ _ hd.ne'] at hi
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hl n) hk.le).trans hi

/-- A single progression and the threshold improvement suffice. A uniform
power estimate on all ratios is not needed as a separate input. -/
theorem Growth.retention (h : Growth a B α) (hB : 1 < B) (ha : 0 < α)
    (hp : Propagates a B α) (hm : ∀ᶠ s : ℝ in atTop, 0 ≤ a s ∧ ∀ t, s ≤ t → a t ≤ a s) :
    ∀ᶠ t : ℝ in atTop, 0 < a t ∧ α * a t ≤ a (B*t) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hm.and hp)
  obtain ⟨s, c, hs, hsR, hc, hlow⟩ := h.tail hB ha R
  obtain ⟨N, hn⟩ := pow_unbounded_of_one_lt (a s / (c*(2*α))) (by norm_num : (1:ℝ) < 2)
  have hc' : 0 < c*(2*α) := by positivity
  filter_upwards [eventually_ge_atTop (B^N*s)] with t ht
  have hs' : s ≤ t := (le_mul_of_one_le_left hs.le (one_le_pow₀ hB.le)).trans ht
  obtain ⟨n, hn₁, hn₂⟩ := exists_nat_pow_near ((one_le_div hs).mpr hs') hB
  have hnt : B^n*s ≤ t := (le_div_iff₀ hs).mp hn₁
  have htn := (div_lt_iff₀ hs).mp hn₂
  have hlo := (hlow (n+1)).trans ((hR t (hsR.trans hs')).1.2 _ htn.le)
  refine ⟨(by positivity : 0 < c * (2*α)^(n+1)).trans_le hlo, ?_⟩
  by_contra! hbad
  have hb := zero_lt_one.trans hB
  let q := t / B^n
  have hq : s ≤ q := (le_div_iff₀' (pow_pos hb n)).mpr hnt
  have hqr := hsR.trans hq
  have he : B^n*q = t := mul_div_cancel₀ _ (pow_pos hb n).ne'
  have hchain := bad_chain hB ha (hs.trans_le hq)
    (a := a) (fun _ h' => (hR _ (hqr.trans h')).1.1)
    (fun _ h' => (hR _ (hqr.trans h')).2) n (by rwa [he])
  rw [he] at hchain
  have hu := hchain.trans (mul_le_mul_of_nonneg_left ((hR s hsR).1.2 q hq) (pow_pos ha n).le)
  have hN : N ≤ n := by
    have he' := ht.trans_lt htn
    have := (pow_lt_pow_iff_right₀ hB).mp ((mul_lt_mul_iff_left₀ hs).mp he')
    omega
  have hbig : a s < (2:ℝ)^n * (c*(2*α)) :=
    ((div_lt_iff₀ hc').mp hn).trans_le (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hN) hc'.le)
  have hlt := mul_lt_mul_of_pos_left hbig (pow_pos ha n)
  rw [show α^n * ((2:ℝ)^n * (c*(2*α))) = c*(2*α)^(n+1) by rw [pow_succ, mul_pow]; ring] at hlt
  exact hlt.not_ge (hlo.trans hu)

end StressTensor.Mirror
end
