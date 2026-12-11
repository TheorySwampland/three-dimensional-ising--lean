module

public import NonGaussianQFT.Annulus.Contraction
public import NonGaussianQFT.Annulus.Geometric
public import NonGaussianQFT.Annulus.Loss
public import NonGaussianQFT.Annulus.Transport

/-! Iteration on a window of separated annuli.
Halving the survival mass is always a lower bound. Thus the additive
transport error, propagated only across this window, is small relative
to the mass still present at each step. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem window_budget_ratio {A d p : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (h : 12 * A ≤ d) :
    A * (p / d + p / d) + A * (4 * (p / d)) ≤ p / 2 := by
  have hh := mul_le_mul_of_nonneg_right h hp
  field_simp
  linarith only [hh]

theorem block_long_zero (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (i : Fin 3) (x : Site) (r : ℕ → ℕ) :
    (block ν x r 0).long x (reflectSite i x) = pin ν i x := by
  rw [Mark.long, show (block ν x r 0).keep = fun _ => 1 from funext (block_keep_zero ν x r),
    sourceLimit_one ν h]
  rfl

private theorem window_induction (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d t N n : ℕ, D ≤ d → 0 < t → 2*n ≤ N →
    ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4 * x i →
    let r := window d t N n
    let b := reflectSite i x
    ∀ j < n, (block ν x r j).Flat x b (r j) ∧ (block ν x r j).LossSmall ν x b (r j) := by
  obtain ⟨A, hA, hmove⟩ := exists_transport ν h
  obtain ⟨B, hB, hloss⟩ := exists_loss ν h
  obtain ⟨D, hD⟩ := exists_nat_gt (12 * A + 4 * B)
  refine ⟨D + 2, by omega, ?_⟩
  intro d t N n hd ht hn i x hx r b
  have hd₂ : 2 ≤ d := by omega
  have hdr : (D : ℝ) ≤ d := by exact_mod_cast (by omega : D ≤ d)
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hs := rad_pos (by omega : 0 < d) ht N 0
  let s := rad d t N 0
  let p (j : ℕ) := (block ν x r j).long x b
  have h₀ : p 0 = pin ν i x := block_long_zero ν h i x r
  have hp (j) : 0 ≤ p j := (block ν x r j).long_nonneg ν h _ _
  have hhalf (l : ℕ) : p l / 2 ≤ p (l+1) :=
    (block ν x r l).half_long_le_union_step ν h x b (r l)
  have hr (l) (hl : l < n) : 0 < r l ∧ 128*r l ≤ s := by
    obtain ⟨h₁, h₂, _⟩ := window_geometry hd₂ ht hn hl
    exact ⟨h₁, le_trans (Nat.mul_le_mul_right _ (by decide : 128 ≤ 512)) h₂⟩
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hf (l : ℕ) (hl : l < j) : (block ν x r l).Flat x b (r l) :=
      (ih l hl (hl.trans hj)).1
    obtain ⟨hrj, hsep, hgap⟩ := window_geometry hd₂ ht hn hj
    have hsum : (∑ l ∈ Finset.range j, p l * ((r j : ℝ) / r l)) ≤ p j / d :=
      window_weighted_sum hd₂ ht hn hj hp (fun l _ => hhalf l)
    constructor
    · intro z hz
      have hz' : 128 * latticeRadius z ≤ s := by
        change latticeRadius z ≤ 4 * window d t N n j at hz
        unfold s
        omega
      have hz'' (l : ℕ) (hl : l < j) : latticeRadius z ≤ r l := by
        apply hz.trans
        exact le_trans (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)) (hgap l hl)
      have hsq : p 0 * Real.sqrt ((latticeRadius z : ℝ) / s) ≤ p j / d := by
        apply le_trans _ (window_sqrt hd₂ ht hn hj hp (fun l _ => hhalf l))
        apply mul_le_mul_of_nonneg_left _ (hp 0)
        apply Real.sqrt_le_sqrt
        exact div_le_div_of_nonneg_right (by exact_mod_cast hz) (by positivity)
      have hpr : p 0 * (∑ l ∈ Finset.range j, (r l : ℝ) / s) ≤ p j / d :=
        window_prefix_sum hd₂ ht hn hj hp (fun l _ => hhalf l)
      have hshift : (∑ l ∈ Finset.range j, p l * ((latticeRadius z : ℝ) / r l)) ≤
          4 * (p j / d) := by
        apply le_trans _ (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4))
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l _ => ?_
        rw [mul_left_comm (4:ℝ), ← mul_div_assoc (4:ℝ)]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hz)
          (by positivity)) (hp _)
      apply (hmove s hs i x hx r j (fun l hl => hr l (hl.trans hj)) hf z hz' hz'').trans
      apply le_trans _ (window_budget_ratio (A := A) (hp j) hd₀ (by linarith))
      rw [← h₀, mul_assoc, mul_add (p 0)]
      exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add hsq hpr) hA.le)
        (mul_le_mul_of_nonneg_left hshift hA.le)
    · intro y hy
      apply (hloss x b r j hf (r j) hrj hgap y hy).trans
      have hG := ν.spinCorrelation_nonneg (y - x)
      apply le_trans (mul_le_mul_of_nonneg_left hsum (mul_nonneg hB.le hG))
      change B * _ * _ ≤ spinCorrelation ν (y - x) * p j / 4
      have he := mul_le_mul_of_nonneg_right (show 4 * B ≤ (d:ℝ) by linarith)
        (mul_nonneg hG (hp j))
      field_simp
      linarith only [he]

/-- A fixed contraction at each successive annulus. -/
theorem exists_window_decay (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ ρ : ℝ, 1/2 ≤ ρ ∧ ρ < 1 ∧
    ∀ d t N n : ℕ, D ≤ d → 0 < t → 2*n ≤ N →
      ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4*x i →
        (block ν x (window d t N n) n).long x (reflectSite i x) ≤ pin ν i x * ρ^n := by
  obtain ⟨D, hD, hi⟩ := window_induction ν h
  obtain ⟨ρ, hρ, hρ', hc⟩ := exists_step_contraction ν h
  let q := max (1/2 : ℝ) ρ
  refine ⟨D, hD, q, le_max_left _ _, max_lt (by norm_num) hρ', ?_⟩
  intro d t N n hd ht hn i x hx
  let r := window d t N n
  have hq : 0 ≤ q := hρ.le.trans (le_max_right _ _)
  suffices hiter : ∀ j ≤ n, (block ν x r j).long x (reflectSite i x) ≤ pin ν i x * q^j from
    hiter n le_rfl
  intro j hj
  induction j with
  | zero => rw [block_long_zero ν h, pow_zero, mul_one]
  | succ j ih =>
    obtain ⟨hf, hl⟩ := hi d t N n hd ht hn i x hx j hj
    have hr := (window_geometry (hD.trans hd) ht hn hj).1
    rw [block_succ, pow_succ', mul_left_comm]
    apply (hc _ _ _ _ hr hf hl).trans
    exact mul_le_mul (le_max_right _ _) (ih (by omega))
      ((block ν x r j).long_nonneg ν h _ _) hq

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
