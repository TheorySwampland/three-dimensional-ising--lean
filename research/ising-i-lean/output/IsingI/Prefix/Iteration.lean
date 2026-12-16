module

public import IsingI.Prefix.Transport
public import IsingI.Prefix.Contraction
public import NonGaussianQFT.Annulus.Geometric
public import NonGaussianQFT.Annulus.BudgetBlock
public import NonGaussianQFT.Annulus.BudgetKeep

/-! Average the cost of the marks and iterate on a geometric sequence of
annuli. This adapts NonGaussianQFT.Annulus.{BudgetKeep, Budget, Iteration}
with the shell condition as the input to the survival estimate. -/

@[expose] public section
noncomputable section
open IsingI.Prefix

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

open Filter

/-- Averaging the deterministic bound incurs only the expected total pin cost. -/
theorem attached_keep_avg_le_of_shell (m : Mark) (ν : CriticalState) (h : VanishingShell ν)
    (i : Fin 3) {x : Site} (hw : ∀ w ∈ m.support, 0 < w i) (hx : 0 < x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Grid.attached n i (fun A => if x ∈ A then m.keep A else 0) ≤
      m.avg (fun W => Grid.survivalLimit W x (reflectSite i x)) +
        pin ν i x * (2 * m.charge (pin ν i)) + ε := by
  have ht : ∀ᶠ n in atTop, ∀ W ∈ m.support.powerset,
      Grid.attached n i (fun A => if x ∈ A ∧ Disjoint A W then 1 else 0) ≤
        Grid.survivalLimit W x (reflectSite i x) +
          pin ν i x * (2 * ∑ w ∈ W, pin ν i w) + ε := by
    refine (eventually_all_finset _).mpr fun W hW => ?_
    have hp : ∀ w ∈ W, 0 < w i := fun w h' => hw w (Finset.mem_powerset.mp hW h')
    exact (Grid.attached_avoid_eventually_lt_of_shell ν h i hp hx (lt_add_of_pos_right _ hε)).mono
      fun _ he => he.le
  filter_upwards [ht] with n hn
  rw [m.attached_keep_avg]
  refine (m.avg_mono fun W hW => hn W (Finset.mem_powerset.mpr hW)).trans_eq ?_
  rw [avg_add, avg_const, avg_add, avg_const_mul, avg_const_mul]
  rfl

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus.Mark

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter

/-- A soft marking experiment has the same comparison as a deterministic
one, with the expected pin cost replacing the sum over a fixed set. -/
theorem Mark.attached_keep_le_of_shell (m : Mark) (ν : CriticalState) (h : VanishingShell ν)
    (i : Fin 3) {x : Site} (hw : ∀ w ∈ m.support, 0 < w i) (hx : 0 < x i)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, Grid.attached n i (fun A => if x ∈ A then m.keep A else 0) ≤
      m.long x (reflectSite i x) + pin ν i x * (2 * m.charge (pin ν i)) + ε := by
  rw [m.long_eq_of_shell ν h]
  exact m.attached_keep_avg_le_of_shell ν h i hw hx ε hε

/-- For a block centered at the pin, the error relative to its unmarked
mass is bounded by the sum of the shell radii divided by the outer scale. -/
theorem exists_attached_block_le_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Grid.attached n i (fun A => if x ∈ A then (block ν x r j).keep A else 0) ≤
          (block ν x r j).long x (reflectSite i x) +
            pin ν i x * (C * ∑ l ∈ Finset.range j, (r l : ℝ) / s) + ε := by
  obtain ⟨C, hC, hblock⟩ := exists_block_budget ν
  refine ⟨2 * C, by positivity, ?_⟩
  intro s hs i x hx r j hr ε hε
  have hb := hblock s hs i x hx r j hr 0 (by
    rw [latticeRadius_eq_zero.mpr rfl, mul_zero]
    exact Nat.zero_le _)
  rw [sub_zero] at hb
  have hw : ∀ w ∈ (block ν x r j).support, 0 < w i := by
    intro w hw'
    have := hb.1 w hw'
    omega
  filter_upwards [(block ν x r j).attached_keep_le_of_shell ν h i (x := x) hw (by omega) ε hε] with n hn
  refine hn.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (pin_pos ν i x).le)) le_rfl)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb.2 (by norm_num)

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem window_budget_ratio {A d p : ℝ} (hp : 0 ≤ p) (hd : 0 < d) (h : 12 * A ≤ d) :
    A * (p / d + p / d) + A * (4 * (p / d)) ≤ p / 2 := by
  have hh := mul_le_mul_of_nonneg_right h hp
  field_simp
  linarith only [hh]

theorem block_long_zero_of_shell (ν : CriticalState) (h : VanishingShell ν)
    (i : Fin 3) (x : Site) (r : ℕ → ℕ) :
    (block ν x r 0).long x (reflectSite i x) = pin ν i x := by
  rw [Mark.long, show (block ν x r 0).keep = fun _ => 1 from funext (block_keep_zero ν x r),
    sourceLimit_one_of_shell ν h]
  rfl

private theorem window_induction (ν : CriticalState) (h : VanishingShell ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ d t N n : ℕ, D ≤ d → 0 < t → 2*n ≤ N →
    ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4 * x i →
    let r := window d t N n
    let b := reflectSite i x
    ∀ j < n, (block ν x r j).Flat x b (r j) ∧ (block ν x r j).LossSmall ν x b (r j) := by
  obtain ⟨A, hA, hmove⟩ := exists_transport_of_shell ν h
  obtain ⟨B, hB, hloss⟩ := exists_loss_of_shell ν h
  obtain ⟨D, hD⟩ := exists_nat_gt (12 * A + 4 * B)
  refine ⟨D + 2, by omega, ?_⟩
  intro d t N n hd ht hn i x hx r b
  have hd₂ : 2 ≤ d := by omega
  have hdr : (D : ℝ) ≤ d := by exact_mod_cast (by omega : D ≤ d)
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hs := rad_pos (by omega : 0 < d) ht N 0
  let s := rad d t N 0
  let p (j : ℕ) := (block ν x r j).long x b
  have h₀ : p 0 = pin ν i x := block_long_zero_of_shell ν h i x r
  have hp (j) : 0 ≤ p j := (block ν x r j).long_nonneg_of_shell ν h _ _
  have hhalf (l : ℕ) : p l / 2 ≤ p (l+1) :=
    (block ν x r l).half_long_le_union_step_of_shell ν h x b (r l)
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
theorem exists_window_decay_of_shell (ν : CriticalState) (h : VanishingShell ν) :
    ∃ D : ℕ, 2 ≤ D ∧ ∃ ρ : ℝ, 1/2 ≤ ρ ∧ ρ < 1 ∧
    ∀ d t N n : ℕ, D ≤ d → 0 < t → 2*n ≤ N →
      ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4*x i →
        (block ν x (window d t N n) n).long x (reflectSite i x) ≤ pin ν i x * ρ^n := by
  obtain ⟨D, hD, hi⟩ := window_induction ν h
  obtain ⟨ρ, hρ, hρ', hc⟩ := exists_step_contraction_of_shell ν h
  let q := max (1/2 : ℝ) ρ
  refine ⟨D, hD, q, le_max_left _ _, max_lt (by norm_num) hρ', ?_⟩
  intro d t N n hd ht hn i x hx
  let r := window d t N n
  have hq : 0 ≤ q := hρ.le.trans (le_max_right _ _)
  suffices hiter : ∀ j ≤ n, (block ν x r j).long x (reflectSite i x) ≤ pin ν i x * q^j from
    hiter n le_rfl
  intro j hj
  induction j with
  | zero => rw [block_long_zero_of_shell ν h, pow_zero, mul_one]
  | succ j ih =>
    obtain ⟨hf, hl⟩ := hi d t N n hd ht hn i x hx j hj
    have hr := (window_geometry (hD.trans hd) ht hn hj).1
    rw [block_succ, pow_succ', mul_left_comm]
    apply (hc _ _ _ _ hr hf hl).trans
    exact mul_le_mul (le_max_right _ _) (ih (by omega))
      ((block ν x r j).long_nonneg_of_shell ν h _ _) hq

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

end
