module

public import IsingI.BoxHit.Avoidance

/-!
# Thin-prefix bound for an entire box

The point estimate fixes the threshold and exponential rate before any
choice of record radius, buffer or constant in the marked comparison.
The same threshold and rate can be used for the point and box events.
-/

@[expose] public section
noncomputable section
namespace IsingI.BoxHit

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid
open Filter

private theorem exists_box_keep_bound {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (hd : 2 ≤ d) (hC : 0 < C) (hρ : 0 < ρ) (htail : HasPrefixTail ν d α C ρ) :
    ∃ J : ℝ, 0 < J ∧ ∀ r L : ℕ, 0 < r → 0 < L →
      ∀ A : ℝ, 0 < A → MarkedBound ν r L A →
      ∀ t N k : ℕ, 0 < t → k ≤ N → L * r ≤ rad d t N k →
      ∀ (i : Fin 3) (x : Site), (rad d t N 0 : ℤ) ≤ 4 * x i →
      ∀ᶠ n in atTop, attached n i (fun S =>
        if ¬ Disjoint S (translate x (box r)) then (marks ν d t N (k / 2) x).keep S else 0) ≤
          A * J * (density ν (rad d t N 0) / density ν r) * rate α ρ ^ (k/2) := by
  obtain ⟨P, hP, hpin⟩ := exists_pin_keep_bound hd hC hρ htail
  obtain ⟨Q, hQ, hcharge⟩ := exists_charge_bound ν
  refine ⟨P + Q + 1, by positivity, ?_⟩
  intro r L hr hL A hA hmarked t N k ht hk hLr i x hx
  have hd' : 0 < d := by omega
  have hs := rad_pos hd' ht N 0
  have hrs := hLr.trans (rad_antitone hd' t N (Nat.zero_le k))
  have hnear := (Nat.le_mul_of_pos_left r hL).trans hLr
  have hqr := density_pos ν hr
  have hqs := density_pos ν hs
  have hrate := rate_pos α ρ
  have hmark := marks_support (ν := ν) hd ht hk (show k / 2 ≤ k by omega) hLr hx
  let ε := A * (density ν (rad d t N 0) / density ν r) * rate α ρ ^ (k/2)
  have hε : 0 < ε := by unfold ε; positivity
  have hcost := (hcharge d t N k r hd ht hk hr hnear x).trans
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (rate_lower α ρ) (k/2)) hQ.le)
  filter_upwards [hmarked.average hs hrs hx _ hmark hε,
    hpin t N (k/2) ht (by omega) i x hx] with n hn hp
  refine hn.trans ((add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity))
      (mul_le_mul_of_nonneg_left hcost (by positivity))) (le_refl ε)).trans_eq ?_)
  unfold ε
  ring

/-- Paying the exponential cost of the small threshold still leaves a
strict exponential decay in the length of the whole prefix. -/
private theorem exists_parameters {α u : ℝ} (hα : 0 < α)
    (hu : 1 / 2 ≤ u) (hu' : u < 1) :
    ∃ β τ : ℝ, 0 < β ∧ β ≤ α ∧ u ≤ τ ∧ τ < 1 ∧
      ∀ k : ℕ, Real.exp (β * (k : ℝ)) * u^(k/2) ≤ 2 * τ^k := by
  let a := Real.sqrt u
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsq : a^2 = u := Real.sq_sqrt (by linarith)
  have ha' : a < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa)
  have hda : 1 ≤ 2 * a := by nlinarith
  let β := min α ((1 - a) / 2)
  have hβ : 0 < β := lt_min hα (by linarith)
  have hβ' : a < Real.exp (-β) :=
    lt_of_lt_of_le (by linarith [show β ≤ (1 - a) / 2 from min_le_right _ _])
      (Real.add_one_le_exp _)
  refine ⟨β, Real.exp β * a, hβ, min_le_left _ _, ?_, ?_, ?_⟩
  · exact le_trans (show u ≤ a by nlinarith)
      (le_mul_of_one_le_left ha.le (Real.one_le_exp_iff.mpr hβ.le))
  · calc
      _ < Real.exp β * Real.exp (-β) := mul_lt_mul_of_pos_left hβ' (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  · intro k
    have hh : u^(k/2) ≤ 2 * a^k := by
      rw [← hsq, ← pow_mul]
      calc
        _ ≤ 2 * a * a^(2*(k/2)) :=
          le_mul_of_one_le_left (pow_nonneg ha.le _) hda
        _ = 2 * a^(2*(k/2) + 1) := by rw [pow_succ', mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ha.le ha'.le (by omega)) (by norm_num)
    rw [Real.exp_mul_natCast, mul_pow, mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)

/-- Lowering the threshold and increasing the rate preserve a point tail. -/
theorem prefix_tail_mono {ν : CriticalState} {d : ℕ} {α β C ρ τ : ℝ}
    (hd : 2 ≤ d) (hC : 0 < C) (hρ : 0 < ρ) (htail : HasPrefixTail ν d α C ρ)
    (hβ : β ≤ α) (hτ : ρ ≤ τ) : HasPrefixTail ν d β C τ := by
  intro t N k ht hk i x hx
  filter_upwards [htail t N k ht hk i x hx] with n hn
  refine le_trans (attached_mono ?_) (hn.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hτ k)
      (mul_nonneg hC.le (density_pos ν (rad_pos (by omega) ht N 0)).le)))
  intro A
  by_cases h : x ∈ A ∧ prefixScore ν d t N k x A < β * (k : ℝ)
  · have h' : x ∈ A ∧ prefixScore ν d t N k x A < α * (k : ℝ) :=
      ⟨h.1, h.2.trans_le (mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg _))⟩
    simp only [h, h', le_refl]
  · rw [ite_eq_right h]
    split <;> norm_num

/-- Starting with a point tail, fix a common threshold and rate for all
boxes satisfying the marked comparison. Only the prefactor and required
buffer depend on the quality of that comparison. -/
theorem exists_common_prefix_tail {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (htail : HasPrefixTail ν d α C ρ) :
    ∃ β B τ : ℝ, 0 < β ∧ β ≤ α ∧ 0 < B ∧ 0 < τ ∧ τ < 1 ∧
      HasPrefixTail ν d β C τ ∧
      ∀ r L : ℕ, 0 < r → 0 < L → ∀ A : ℝ, 0 < A → MarkedBound ν r L A →
        HasBoxPrefixTail ν d r L β (A * B) τ := by
  obtain ⟨J, hJ, hkeep⟩ := exists_box_keep_bound hd hC hρ htail
  obtain ⟨β, τ, hβ, hb, htau, hτ, hcut⟩ :=
    exists_parameters hα (rate_lower α ρ) (rate_lt hα hρ')
  have hρτ := (le_rate α ρ).trans htau
  refine ⟨β, 2 * J, τ, hβ, hb, by positivity, hρ.trans_le hρτ, hτ,
    prefix_tail_mono hd hC hρ htail hb hρτ, ?_⟩
  intro r L hr hL A hA hmarked t N k ht hk hLr i x hx
  have hr₀ := density_pos ν hr
  have hs₀ := density_pos ν (rad_pos (by omega : 0 < d) ht N 0)
  filter_upwards [hkeep r L hr hL A hA hmarked t N k ht hk hLr i x hx] with n hn
  refine (attached_mono (r := n) (i := i)
    (fun S => thin_le_keep ν d t N k (k/2) r (by omega) x S β)).trans ?_
  rw [attached_const_mul]
  refine (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans ?_
  let H := A * J * (density ν (rad d t N 0) / density ν r)
  have hH : 0 < H := by unfold H; positivity
  calc
    _ = H * (Real.exp (β * (k : ℝ)) * rate α ρ ^ (k/2)) := by unfold H; ring
    _ ≤ H * (2 * τ^k) := mul_le_mul_of_nonneg_left (hcut k) hH.le
    _ = _ := by unfold H density; ring

/-- The box-tail conclusion with the common point threshold left implicit. -/
theorem exists_box_prefix_tail {ν : CriticalState} {d : ℕ} {α C ρ : ℝ}
    (hd : 2 ≤ d) (hα : 0 < α) (hC : 0 < C) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (htail : HasPrefixTail ν d α C ρ) :
    ∃ β B τ : ℝ, 0 < β ∧ β ≤ α ∧ 0 < B ∧ 0 < τ ∧ τ < 1 ∧
      ∀ r L : ℕ, 0 < r → 0 < L → ∀ A : ℝ, 0 < A → MarkedBound ν r L A →
        HasBoxPrefixTail ν d r L β (A * B) τ := by
  obtain ⟨β, B, τ, hβ, hb, hB, ht, hτ, _, h⟩ :=
    exists_common_prefix_tail hd hα hC hρ hρ' htail
  exact ⟨β, B, τ, hβ, hb, hB, ht, hτ, h⟩

end IsingI.BoxHit
end
