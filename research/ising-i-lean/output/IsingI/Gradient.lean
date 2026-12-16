module

public import NonGaussianQFT.Cutoff.Fill
import NonGaussianQFT.Energy.Covariance
import NonGaussianQFT.Sliding.Actual

/-! Gradient estimate for the last correction in the annular filling argument.
The last layer has radius `t`. The correction radius `r` may be any positive
integer at most `t`, with no absolute upper bound on either radius. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

private theorem gradientSq_add_le (u v : Profile) :
    gradientSq (u + v) ≤ 2 * (gradientSq u + gradientSq v) := by
  have hdot (x y : Profile) : dot (x + y) (x + y) ≤ 2 * (dot x x + dot y y) := by
    have h := dot_nonneg (x - y)
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply] at h ⊢
    linarith only [h]
  unfold gradientSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_add (shift (Pi.single i 1)), add_sub_add_comm]
  exact hdot _ _

private theorem gradientSq_smul (c : ℝ) (u : Profile) :
    gradientSq (c • u) = c ^ 2 * gradientSq u := by
  unfold gradientSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul (shift (Pi.single i 1)), ← smul_sub, map_smul, map_smul dot,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

/-- The last weighted gradient of a sum is controlled by the sum of the
weighted gradients. A factor of two in the weight decrease absorbs the
partial sum at each step of the quadratic estimate. -/
theorem weighted_gradient_sum_le (u : ℕ → Profile) (q : ℕ → ℝ)
    (hq : ∀ j, 0 ≤ q j) (N : ℕ) (hdec : ∀ j < N, 2 * q (j+1) ≤ q j) :
    q N * gradientSq (∑ j ∈ Finset.range N, u j) ≤
      2 * ∑ j ∈ Finset.range N, q (j+1) * gradientSq (u j) := by
  induction N with
  | zero => simp [gradientSq]
  | succ N ih =>
    let v := ∑ j ∈ Finset.range N, u j
    have hprev := ih fun j hj => hdec j (Nat.lt_succ_of_lt hj)
    have hstep := mul_le_mul_of_nonneg_right (hdec N (Nat.lt_succ_self _)) (gradientSq_nonneg v)
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine (mul_le_mul_of_nonneg_left (gradientSq_add_le v (u N)) (hq _)).trans ?_
    change q N * gradientSq v ≤ _ at hprev
    linarith only [hprev, hstep]

private theorem weight_decreases {d t N : ℕ} (hd : 2 ≤ d) {L : ℝ} (hL : 1 ≤ L)
    (hL' : L ≤ 2) (j : ℕ) (hj : j < N) :
    let w := (d : ℝ)^24 * L
    2 * (w^(j+1) * (rad d t N (j+1) : ℝ)^2) ≤ w^j * (rad d t N j : ℝ)^2 := by
  intro w
  have hrad : (rad d t N j : ℝ) = (rad d t N (j+1) : ℝ) * (d : ℝ)^16 := by
    have h := rad_mul d t (Nat.le_succ j) hj
    rw [show j.succ - j = 1 by omega, Nat.mul_one] at h
    exact_mod_cast h.symm
  have hpow : 2 * L ≤ (d : ℝ)^8 :=
    (show 2 * L ≤ (2 : ℝ)^8 by linarith).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hd) _)
  have hw : 0 ≤ w := mul_nonneg (by positivity) (zero_le_one.trans hL)
  rw [hrad, pow_succ]
  have h := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ w^j * (rad d t N (j+1) : ℝ)^2 * (d : ℝ)^24 by positivity)
  unfold w at h ⊢
  linarith only [h]

/-- The record controls the outer susceptibility at the last layer.
The sliding infrared inequality transports its gradient weight to `r`. -/
private theorem last_weight {ν : CriticalState} {r t s N : ℕ} {C H w : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hC : 0 < C) (hw : 0 < w)
    (hrec : boxSusceptibility ν s ≤ C * w^N * boxSusceptibility ν t)
    (hIR : boxSusceptibility ν t / (t : ℝ)^2 ≤ H * (boxSusceptibility ν r / (r : ℝ)^2)) :
    (r : ℝ)^2 / boxSusceptibility ν r ≤
      C * H / boxSusceptibility ν s * (w^N * (t : ℝ)^2) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] at hIR
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (ν.boxSusceptibility_pos r) (ν.boxSusceptibility_pos s)]
  calc
    _ ≤ (r : ℝ)^2 * (C * w^N * boxSusceptibility ν t) :=
      mul_le_mul_of_nonneg_left hrec (sq_nonneg _)
    _ = C * w^N * (boxSusceptibility ν t * (r : ℝ)^2) := by ring
    _ ≤ C * w^N * (H * boxSusceptibility ν r * (t : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hIR (by positivity)
    _ = _ := by ring

/-- Estimate (30) for any choice of profiles and target. The constant is
uniform in the last radius, the correction radius and the number of layers. -/
theorem exists_fill_gradient_le (ν : CriticalState) {C₀ : ℝ} (h₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ d t N r : ℕ, 2 ≤ d → 0 < t → 0 < r → r ≤ t →
      ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C₀ * w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ (v : Profile) (b : ℕ → Profile) (T : ℝ),
        (r : ℝ)^2 / boxSusceptibility ν r * gradientSq (fill v b T N) ≤
          K / T^2 / boxSusceptibility ν s *
            ∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (piece v b T j) := by
  obtain ⟨H, hH, hIR⟩ := ν.selectionSlidingInfrared
  have hC := zero_lt_one.trans_le h₀
  refine ⟨2 * C₀ * H, by positivity, ?_⟩
  intro d t N r hd ht hr hrt L hL hL' s w hrec v b T
  let u := piece v b T
  let q (j : ℕ) := w^j * (rad d t N j : ℝ)^2
  have hw : 0 < w := mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (zero_lt_one.trans_le hL)
  have hq (j : ℕ) : 0 ≤ q j := by unfold q; positivity
  have hS := ν.boxSusceptibility_pos s
  have hlast : (r : ℝ)^2 / boxSusceptibility ν r ≤ C₀ * H / boxSusceptibility ν s * q N := by
    have hN := hrec N le_rfl
    rw [rad_last] at hN
    rw [show q N = w^N * (t : ℝ)^2 by simp only [q, rad_last]]
    exact last_weight hr ht hC hw hN (hIR t r hr hrt)
  have hsum : q N * gradientSq (∑ j ∈ Finset.range N, u j) ≤
      2 * ∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (u j) := by
    refine (weighted_gradient_sum_le u q hq N (weight_decreases hd hL hL')).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    unfold q cost
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (dot_nonneg _)) (pow_nonneg hw.le _)
  rw [fill, gradientSq_smul, inv_pow, mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hlast (gradientSq_nonneg _)) (inv_nonneg.mpr (sq_nonneg T)))
  rw [mul_assoc (C₀ * H / boxSusceptibility ν s)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum
    (by positivity : 0 ≤ C₀ * H / boxSusceptibility ν s))
      (inv_nonneg.mpr (sq_nonneg T))).trans_eq ?_
  dsimp only [u]
  ring

/-- The weighted price of one selected site uses the radius at the next
index. This follows from the existing bounds on the clipped pieces and covers. -/
private theorem exists_gradient_card_le (ν : CriticalState) {C₀ : ℝ} (h₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ d t N r : ℕ, 2 ≤ d → 0 < t → 0 < r → r ≤ t →
      ∀ L : ℝ, 1 ≤ L → L ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C₀ * w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ (n : ℕ) (α T : ℝ) (a : Site) (A : Finset Site),
        (r : ℝ)^2 / boxSusceptibility ν r *
          gradientSq (fill (shift a (tent s)) (layer ν d t N n α a A) T N) ≤
        K / T^2 / boxSusceptibility ν s * ∑ j ∈ Finset.range N,
          w^(j+1) * ((rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1))) *
            ((selected ν d t N n α a A j).card : ℝ) := by
  obtain ⟨G, hG, hgrad⟩ := exists_fill_gradient_le ν h₀
  obtain ⟨P, hP, hpiece⟩ := exists_piece_cost_le
  obtain ⟨F, hF, hcover⟩ := exists_cost_cover ν
  refine ⟨G * P * F, by positivity, ?_⟩
  intro d t N r hd ht hr hrt L hL hL' s w hrec n α T a A
  let b := layer ν d t N n α a A
  let Y (j : ℕ) := (rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1))
  let M (j : ℕ) := ((selected ν d t N n α a A j).card : ℝ)
  have hw : 0 < w := mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (zero_lt_one.trans_le hL)
  have hS := ν.boxSusceptibility_pos s
  have hsum :
      (∑ j ∈ Finset.range N, w^(j+1) * cost (rad d t N (j+1)) (b j)) ≤
        F * ∑ j ∈ Finset.range N, w^(j+1) * Y j * M j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hj := rad_pos (by omega : 0 < d) ht N (j+1)
    calc
      _ ≤ w^(j+1) * (F * Y j * M j) :=
        mul_le_mul_of_nonneg_left (hcover _ hj _) (by positivity)
      _ = _ := by ring
  have hb : ∀ j < N, ∀ x, 0 ≤ b j x := fun _ _ _ => cover_nonneg _ _ _ _
  refine (hgrad d t N r hd ht hr hrt L hL hL' hrec _ _ _).trans ?_
  have hbound := (hpiece d t N hd ht L hL hL' a b T hb).trans
    (mul_le_mul_of_nonneg_left hsum hP.le)
  refine (mul_le_mul_of_nonneg_left hbound
    (by positivity : 0 ≤ G / T^2 / boxSusceptibility ν s)).trans_eq ?_
  dsimp only [Y, M]
  ring

private theorem gradient_normalization {B C D Y S α n q : ℝ}
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hY : 0 ≤ Y) (hS : 0 < S)
    (hα : 0 < α) (hn : 1 ≤ n) (hq : q < 1) :
    B / (α*n)^2 / S * (C * Y * (D*S) * (2*n + 4/(1-q))) ≤
      (B * C * D * (2 + 4/(1-q)) / α^2) * Y / n := by
  have hq' := sub_pos.mpr hq
  have htail : 2*n + 4/(1-q) ≤ (2 + 4/(1-q))*n := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hn)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail
    (by positivity : 0 ≤ C * Y * (D*S))) (by positivity : 0 ≤ B / (α*n)^2 / S)).trans_eq ?_
  field_simp

/-- Expected gradient price of the filled tent. The early layers cost order
`n` in total and the later layers have a summable geometric tail. The target
normalization contributes the square of the reciprocal of `n`. -/
theorem HasPrefixTail.exists_gradient_bound {ν : CriticalState} {d : ℕ} {α C ρ q C₀ : ℝ}
    (h : HasPrefixTail ν d α C ρ) (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C)
    (hρ : 0 < ρ) (_hq : ρ < q) (hq' : q < 1) (h₀ : 1 ≤ C₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ t N n : ℕ, 0 < t → 0 < n → n ≤ N →
      ∀ r : ℕ, 0 < r → r ≤ t →
      ∀ L : ℝ, 1 ≤ L → L ≤ 2 → L^2*ρ ≤ q → (L^2)^n ≤ 2 →
      let s := rad d t N 0
      let w := (d : ℝ)^24 * L
      (∀ j : ℕ, j ≤ N → boxSusceptibility ν s ≤ C₀*w^j * boxSusceptibility ν (rad d t N j)) →
      ∀ (i : Fin 3) (a : Site), 3 * (s : ℤ) ≤ 2 * a i →
      ∀ᶠ R in atTop, Grid.attached R i (fun A =>
        (r : ℝ)^2 / boxSusceptibility ν r *
          gradientSq (fill (shift a (tent s)) (layer ν d t N n α a A) (α*(n : ℝ)) N)) ≤
        K * ((s : ℝ)^3 / boxSusceptibility ν s) / n := by
  obtain ⟨B, hB, hcost⟩ := exists_gradient_card_le ν h₀
  obtain ⟨D, hD, hcard⟩ := h.exists_selected_card_le hd hα hC hρ
  have h₀' : 0 < C₀ := zero_lt_one.trans_le h₀
  have hq₀ := sub_pos.mpr hq'
  refine ⟨B * C₀ * D * (2 + 4/(1-q)) / α^2, by positivity, ?_⟩
  intro t N n ht hn hnN r hr hrt L hL hL' hLρ hpow s w hrec i a ha
  let S := boxSusceptibility ν s
  let Y := (s : ℝ)^3 / S
  let M := fun j A => ((selected ν d t N n α a A j).card : ℝ)
  let P := fun j => w^(j+1) *
    ((rad d t N (j+1) : ℝ)^3 / boxSusceptibility ν (rad d t N (j+1)))
  let b := fun j => if j < n then (1 : ℝ) else ρ^j
  have hS : 0 < S := ν.boxSusceptibility_pos _
  have hY : 0 ≤ Y := by dsimp only [Y]; positivity
  have hw : 0 < w := mul_pos (pow_pos (Nat.cast_pos.mpr (by omega)) _) (zero_lt_one.trans_le hL)
  have hP (j : ℕ) : 0 ≤ P j := by
    dsimp only [P]
    have := ν.boxSusceptibility_pos (rad d t N (j+1))
    positivity
  have hb (j : ℕ) : 0 ≤ b j := by unfold b; split <;> positivity
  have hfill := hcost d t N r hd ht hr hrt L hL hL' hrec n α (α*n) a
  filter_upwards [hcard t N n ht hnN i a ha] with R hcount
  refine (Grid.attached_mono hfill).trans ?_
  change Grid.attached R i (fun A =>
    B / (α*n)^2 / S * ∑ j ∈ Finset.range N, P j * M j A) ≤ _
  rw [Grid.attached_const_mul, Grid.attached_sum R i _ (fun j A => P j * M j A)]
  simp only [Grid.attached_const_mul]
  refine le_trans ?_ (gradient_normalization hB h₀' hD hY hS hα
    (by exact_mod_cast hn : 1 ≤ (n : ℝ)) hq')
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (record_geometric_sum_le hρ hq' hL hL' hLρ hpow N) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hstep : P j ≤ C₀ * Y * (L^2)^(j+1) := record_layer_le ν hL hj' hrec
  calc
    _ ≤ P j * (D * S * b j) :=
      mul_le_mul_of_nonneg_left (hcount j hj'.le) (hP j)
    _ ≤ (C₀ * Y * (L^2)^(j+1)) * (D * S * b j) :=
      mul_le_mul_of_nonneg_right hstep (mul_nonneg (mul_pos hD hS).le (hb j))
    _ = _ := by dsimp only [b]; ring

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
