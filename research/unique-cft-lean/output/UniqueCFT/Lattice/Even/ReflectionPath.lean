module

public import NonGaussianQFT.Sliding.Difference

/-! A quantitative continuity bound for a mixed reflection pairing.
Simultaneously translating both half-space observables by one unit
changes the separation by two. No bond reflection is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Sliding.Observable

variable {ν : CriticalState} {m : LatticeMirror}

/-- The pair depends on the sum of the depths at the even separations. -/
def EvenPair (ν : CriticalState) (A B : ℕ → Observable m) : Prop :=
  ∀ i j k : ℕ, i + j = 2 * k → pair ν (A i) (B j) = pair ν (A k) (B k)

/-- Boundedness at a fixed lattice spacing, without uniformity in the mesh. -/
def BoundedPath (A : ℕ → Observable m) : Prop :=
  ∃ C : ℝ, ∀ j σ, |(A j).obs σ| ≤ C

variable {A B : ℕ → Observable m}

theorem BoundedPath.sub (ha : BoundedPath A) (hb : BoundedPath B) :
    BoundedPath (fun n => (A n).sub (B n)) := by
  obtain ⟨U, hu⟩ := ha
  obtain ⟨V, hv⟩ := hb
  exact ⟨U + V, fun n σ => (abs_sub _ _).trans (add_le_add (hu n σ) (hv n σ))⟩

theorem EvenPair.sub (haa : EvenPair ν A A) (hbb : EvenPair ν B B)
    (hab : EvenPair ν A B) :
    EvenPair ν (fun n => (A n).sub (B n)) (fun n => (A n).sub (B n)) := by
  intro i j k he
  simp only [pair_sub_left, pair_sub_right]
  rw [haa i j k he, hab i j k he, hbb i j k he, pair_comm ν (B i) (A j),
    hab j i k (by omega), pair_comm ν (B k) (A k)]

private theorem diagonal_bound (ν : CriticalState) (ha : BoundedPath A) :
    ∃ C : ℝ, ∀ n, pair ν (A n) (A n) ≤ C := by
  obtain ⟨C, h⟩ := ha
  refine ⟨C * C, fun n => (le_abs_self _).trans ?_⟩
  unfold pair
  rw [← Real.norm_eq_abs]
  have hi := norm_integral_le_of_norm_le
    (μ := ν.val.toMeasure) (f := fun σ => (A n).obs (σ ∘ m.site) * (A n).obs σ)
    (integrable_const (C * C)) (Filter.Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (h _ _) (h _ _) (abs_nonneg _) ((abs_nonneg _).trans (h n σ)))
  simpa using hi

private theorem convex_drop {a : ℕ → ℝ} (hp : ∀ n, 0 ≤ a n)
    (ht : Antitone a) (hc : Antitone (dec a)) {k i j : ℕ} (hki : k ≤ i) (hij : i ≤ j) :
    (k : ℝ) * |a i - a j| ≤ |(i : ℝ) - j| * a 0 := by
  have hd := interval_drop hc 0 k
  rw [zero_add] at hd
  have hu : (k : ℝ) * dec a k ≤ a 0 := hd.trans (sub_le_self _ (hp k))
  have hx : (k : ℝ) * (a i - a j) ≤ ((j : ℝ) - i) * a 0 := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      have hstep := (mul_le_mul_of_nonneg_left (hc (hki.trans hj))
        (Nat.cast_nonneg (α := ℝ) k)).trans hu
      rw [Nat.cast_succ]
      unfold dec at hstep
      linarith only [hstep, ih]
  rw [abs_of_nonneg (sub_nonneg.mpr (ht hij)), abs_of_nonpos (sub_nonpos.mpr
    (Nat.cast_le.mpr hij)), neg_sub]
  exact hx

private theorem reflected_drop (ha : BoundedPath A) (haa : EvenPair ν A A)
    {k i j : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    (k : ℝ) * |pair ν (A i) (A i) - pair ν (A j) (A j)| ≤
      |(i : ℝ) - j| * pair ν (A 0) (A 0) := by
  have hp (n : ℕ) := Observable.pair_nonneg ν (A n)
  have hc := (reflected_drops (a := fun n => pair ν (A n) (A n)) (A := A) haa).1
  obtain ⟨C, hC⟩ := diagonal_bound ν ha
  have ht := antitone_of_convex_bounded hC hc
  rcases le_total i j with h | h
  · exact convex_drop hp ht (dec_antitone hc) hi h
  · rw [abs_sub_comm, abs_sub_comm (i : ℝ)]
    exact convex_drop hp ht (dec_antitone hc) hj h

/-- Mixed pairing estimate at a safe depth k. The constants on the right
are the initial self-pairings of the two possibly different packets. -/
theorem even_pair_increment (ha : BoundedPath A) (hb : BoundedPath B)
    (haa : EvenPair ν A A) (hbb : EvenPair ν B B) (hab : EvenPair ν A B)
    {k i j : ℕ} (hi : k ≤ i) (hj : k ≤ j) :
    (k : ℝ) * |pair ν (A i) (B i) - pair ν (A j) (B j)| ≤
      |(i : ℝ) - j| * (2 * (pair ν (A 0) (A 0) + pair ν (B 0) (B 0))) := by
  have h₁ := reflected_drop ha haa hi hj
  have h₂ := reflected_drop hb hbb hi hj
  have h₃ := reflected_drop (ha.sub hb) (haa.sub hbb hab) hi hj
  have he (n : ℕ) : pair ν ((A n).sub (B n)) ((A n).sub (B n)) =
      pair ν (A n) (A n) + pair ν (B n) (B n) - 2 * pair ν (A n) (B n) := by
    rw [pair_sub_left, pair_sub_right, pair_sub_right, pair_comm ν (B n) (A n)]
    ring
  have hu : pair ν ((A 0).sub (B 0)) ((A 0).sub (B 0)) ≤
      2 * (pair ν (A 0) (A 0) + pair ν (B 0) (B 0)) := by
    rw [he]
    linarith only [Observable.abs_pair_le ν (A 0) (B 0), neg_le_abs (pair ν (A 0) (B 0))]
  have hh := h₃.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
  rw [he i, he j] at hh
  have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  rw [← abs_of_nonneg hn, ← abs_mul] at h₁ h₂ hh ⊢
  obtain ⟨h₁l, h₁r⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂r⟩ := abs_le.mp h₂
  obtain ⟨h₃l, h₃r⟩ := abs_le.mp hh
  have hpos := mul_nonneg (abs_nonneg ((i : ℝ) - j))
    (add_nonneg (Observable.pair_nonneg ν (A 0)) (Observable.pair_nonneg ν (B 0)))
  apply abs_le.mpr
  constructor <;> linarith only [h₁l, h₁r, h₂l, h₂r, h₃l, h₃r, hpos]

end UniqueCFT.Sampling
end
