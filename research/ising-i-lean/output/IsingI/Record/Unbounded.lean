module

public import IsingI.Record.Interval
import NonGaussianQFT.Growth
import NonzeroQFT.ContactKernel

/-! Unbounded critical susceptibility growth forces the initial bubble
record to escape every finite interval for a sufficiently small exponent. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Record

private theorem mass_le_bubble (ν : CriticalState) {r : ℕ} (hr : 0 < r) :
    mass ν r ≤ 27 * bubble ν r := by
  have hcard : ((box r).card : ℝ) ≤ 27 * (r : ℝ)^3 := by
    simpa [show (2 + 1 : ℝ)^3 = 27 by norm_num] using card_box_mul_le 1 r hr
  rw [mass, div_le_iff₀ (by positivity)]
  calc
    boxSusceptibility ν r ^ 2 ≤ ((box r).card : ℝ) * bubble ν r :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ 27 * (r : ℝ)^3 * bubble ν r :=
      mul_le_mul_of_nonneg_right hcard (bubble_nonneg ν r)
    _ = _ := by ring

/-- Rounding up to a dyadic radius loses at most a factor two in the
radius. The square bubble itself increases. -/
private theorem dyadic_comparison (ν : CriticalState) {δ ε : ℝ}
    (hδ : 0 < δ) (hle : δ ≤ ε) {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, boxSusceptibility ν n ^ 2 / (n : ℝ)^(3 + ε) ≤
      27 * (2 : ℝ)^δ * (bubble ν (2^j) / ((2 : ℝ)^j)^δ) := by
  let j := Nat.log 2 n + 1
  have hj : n ≤ 2^j := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hj' : (2 : ℝ)^j ≤ 2 * n := by
    have ha : 2^j ≤ 2 * n := by
      rw [show j = Nat.log 2 n + 1 from rfl, pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
    exact_mod_cast ha
  have hsub : box n ⊆ box (2^j) := fun _ hx =>
    mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans hj)
  have hmono : bubble ν n ≤ bubble ν (2^j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : (n : ℝ)^δ ≤ (n : ℝ)^ε :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hle
  have hB := bubble_nonneg ν (2^j)
  refine ⟨j, ?_⟩
  calc
    _ = mass ν n / (n : ℝ)^ε := by
      rw [Real.rpow_add hn', Real.rpow_ofNat, mass]
      ring
    _ ≤ (27 * bubble ν (2^j)) / (n : ℝ)^ε :=
      div_le_div_of_nonneg_right ((mass_le_bubble ν hn).trans
        (mul_le_mul_of_nonneg_left hmono (by norm_num))) (by positivity)
    _ ≤ (27 * bubble ν (2^j)) / (n : ℝ)^δ :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = 27 * (2 : ℝ)^δ * (bubble ν (2^j) / (2 * (n : ℝ))^δ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn'.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB
      (by positivity) (Real.rpow_le_rpow (by positivity) hj' hδ.le)) (by positivity)

/-- All exponent losses below the known supervolume exponent give an
unbounded normalized dyadic square bubble. -/
theorem exists_unbounded_exponent (ν : CriticalState) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ ≤ ε → ∀ C : ℝ,
      ∃ j : ℕ, C < bubble ν (2^j) / ((2 : ℝ)^j)^δ := by
  obtain ⟨ε, hε, _, hχ⟩ := ν.hasSupervolumeSusceptibility
  refine ⟨ε, hε, ?_⟩
  intro δ hδ hle C
  have hpos : 0 < 27 * (2 : ℝ)^δ := by positivity
  obtain ⟨n, hn⟩ := hχ (max 0 (27 * (2 : ℝ)^δ * C))
  have hn₀ : 0 < n := by
    by_contra! h
    have hz := Nat.eq_zero_of_le_zero h
    have hh := (le_max_left _ _).trans_lt hn
    rw [hz, Nat.cast_zero, Real.zero_rpow (by positivity), div_zero] at hh
    exact lt_irrefl _ hh
  obtain ⟨j, hj⟩ := dyadic_comparison ν hδ hle hn₀
  exact ⟨j, lt_of_mul_lt_mul_left (((le_max_right _ _).trans_lt hn).trans_le hj) hpos.le⟩

/-- Pick a past value exceeding every normalized bubble up to R. Requiring
the slow interval to reach this past value forces its record above R. -/
theorem exists_large_record_interval (ν : CriticalState) (h : ¬ UniformBubble ν)
    {δ : ℝ} (hδ : 0 < δ)
    (hub : ∀ C : ℝ, ∃ j : ℕ, C < bubble ν (2^j) / ((2 : ℝ)^j)^δ)
    (R H : ℕ) (hH : 0 < H) :
    ∃ r n : ℕ, IsBubbleRecord ν δ r ∧ R ≤ r ∧ H * r < n ∧
      ∀ u : ℕ, r ≤ u → u ≤ n → boxSusceptibility ν n ≤
        ((n : ℝ) / u) ^ ((3 + 2*δ)/2) * boxSusceptibility ν u := by
  let f (i : ℕ) := bubble ν i / (i : ℝ)^δ
  obtain ⟨i, _, hi⟩ := (Finset.range (R+1)).exists_max_image f
    ⟨R, Finset.mem_range_succ_iff.mpr le_rfl⟩
  obtain ⟨j, hj⟩ := hub (f i)
  obtain ⟨r, n, hr, hn, hmax, hrec⟩ :=
    exists_record_interval_full ν h hδ (max H (2^j)) (hH.trans_le (le_max_left _ _))
  have hjn : 2^j ≤ n := (le_max_right _ _).trans
    ((Nat.le_mul_of_pos_right _ hr.pos).trans hn.le)
  refine ⟨r, n, hr, ?_, (Nat.mul_le_mul_right _ (le_max_left _ _)).trans_lt hn, hrec⟩
  by_contra! hsmall
  exact hj.not_ge ((hmax j hjn).trans (hi r (Finset.mem_range.mpr (by omega))))

end Record

end IsingI
end
