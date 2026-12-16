module

public import IsingI.Record.Basic
import NonGaussianQFT.RecordScale

/-! Extract a long interval of slow susceptibility growth after a dyadic
bubble record. The right endpoint need not be a power of two. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit

namespace Record

/-- Take the largest normalized bubble among all dyadic radii up to n.
The unfinished outer shell costs at most 216 times the mass at n. -/
theorem exists_prior_record (ν : CriticalState) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) :
    ∃ r : ℕ, IsBubbleRecord ν δ r ∧ r ≤ n ∧
      (∀ j : ℕ, 2^j ≤ n → bubble ν (2^j) / ((2 : ℝ)^j)^δ ≤ bubble ν r / (r : ℝ)^δ) ∧
      bubble ν n ≤ 216 * mass ν n + ((n : ℝ) / r)^δ * bubble ν r := by
  let k := Nat.log 2 n
  let f (j : ℕ) := bubble ν (2^j) / ((2 : ℝ)^j)^δ
  obtain ⟨i, hi, hmax⟩ := (Finset.range (k+1)).exists_max_image f
    ⟨k, Finset.mem_range_succ_iff.mpr le_rfl⟩
  have hk : 2^k ≤ n := Nat.pow_log_le_self 2 hn.ne'
  have hin : 2^i ≤ n :=
    (Nat.pow_le_pow_right (by decide) (Finset.mem_range_succ_iff.mp hi)).trans hk
  have hcomp (j : ℕ) (hj : 2^j ≤ n) :
      bubble ν (2^j) ≤ ((2 : ℝ)^j / (↑(2^i : ℕ) : ℝ))^δ * bubble ν (2^i) := by
    have h := hmax j (Finset.mem_range_succ_iff.mpr (Nat.le_log_of_pow_le (by decide) hj))
    unfold f at h
    push_cast
    rw [Real.div_rpow (by positivity) (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity), mul_comm _ (bubble ν (2^i))]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  have hn' : n ≤ 2 * 2^k := by
    rw [mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  refine ⟨2^i, ⟨⟨i, rfl⟩, fun j hj => hcomp j (hj.trans hin)⟩, hin, ?_,
    (shell_bound ν (by positivity) hk hn').trans (add_le_add_right ?_ _)⟩
  · intro j hj
    push_cast
    exact hmax j (Finset.mem_range_succ_iff.mpr (Nat.le_log_of_pow_le (by decide) hj))
  refine (hcomp k hk).trans (mul_le_mul_of_nonneg_right ?_ (bubble_nonneg _ _))
  exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
    (by exact_mod_cast hk) (by positivity)) hδ.le

/-- Susceptibility squared divided by the volume and two exponent losses. -/
private def score (ν : CriticalState) (δ : ℝ) (r : ℕ) :=
  boxSusceptibility ν r ^ 2 / (r : ℝ) ^ (3 + 2*δ)

private theorem score_eq (ν : CriticalState) (δ : ℝ) {r : ℕ} (hr : 0 < r) :
    score ν δ r = mass ν r / (r : ℝ) ^ (2*δ) := by
  unfold score mass
  rw [Real.rpow_add (Nat.cast_pos.mpr hr), Real.rpow_ofNat]
  ring

/-- If a uniform square bubble bound fails then, starting at some dyadic
record, the normalized susceptibility must drop by any prescribed factor. -/
private theorem exists_drop (ν : CriticalState) (h : ¬ UniformBubble ν)
    {δ X : ℝ} (hδ : 0 < δ) (hX : 0 < X) :
    ∃ r n : ℕ, IsBubbleRecord ν δ r ∧ r ≤ n ∧
      (∀ j : ℕ, 2^j ≤ n → bubble ν (2^j) / ((2 : ℝ)^j)^δ ≤ bubble ν r / (r : ℝ)^δ) ∧
      X * score ν δ n < score ν δ r := by
  obtain ⟨C, hC, hbound⟩ := exists_bubble_bound_of_bubbleRecord ν hδ
  unfold UniformBubble at h
  push Not at h
  obtain ⟨n, hn, hbad⟩ := h (216 + X * C) (by positivity)
  have hn₀ : 0 < n := by omega
  obtain ⟨r, hr, hrn, hmax, hb⟩ := exists_prior_record ν hδ hn₀
  have hr₀ := hr.pos
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr₀
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  have hbr : bubble ν r ≤ C * mass ν r := by
    unfold mass
    rw [← mul_div_assoc]
    exact hbound r hr
  have hbad' : (216 + X * C) * mass ν n < bubble ν n := by
    unfold mass
    rw [← mul_div_assoc]
    exact hbad
  have hstep : X * mass ν n < ((n : ℝ) / r)^δ * mass ν r := by
    have hcomp := hb.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left hbr (show 0 ≤ ((n : ℝ) / r)^δ by positivity)) _)
    apply lt_of_mul_lt_mul_left _ hC.le
    linarith only [hbad', hcomp]
  have hstep' : X * mass ν n < ((n : ℝ) / r)^(2*δ) * mass ν r := by
    refine hstep.trans_le (mul_le_mul_of_nonneg_right ?_ (mass_pos ν hr₀).le)
    exact Real.rpow_le_rpow_of_exponent_le ((one_le_div hr').mpr (Nat.cast_le.mpr hrn))
      (by linarith)
  refine ⟨r, n, hr, hrn, hmax, ?_⟩
  rw [score_eq ν δ hn₀, score_eq ν δ hr₀, ← mul_div_assoc,
    div_lt_iff₀ (by positivity)]
  apply hstep'.trans_eq
  rw [Real.div_rpow hn'.le hr'.le]
  ring

/-- Pick the minimum of the normalized susceptibility between the record and
the bad endpoint. Comparing with the endpoint forces the minimum to lie
beyond any fixed multiple of the record, by monotonicity of susceptibility. -/
theorem exists_record_interval_full (ν : CriticalState) (h : ¬ UniformBubble ν)
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) (hH : 0 < H) :
    ∃ r n : ℕ, IsBubbleRecord ν δ r ∧ H * r < n ∧
      (∀ j : ℕ, 2^j ≤ n → bubble ν (2^j) / ((2 : ℝ)^j)^δ ≤ bubble ν r / (r : ℝ)^δ) ∧
      ∀ u : ℕ, r ≤ u → u ≤ n → boxSusceptibility ν n ≤
        ((n : ℝ) / u) ^ ((3 + 2*δ)/2) * boxSusceptibility ν u := by
  let X := (H : ℝ) ^ (3 + 2*δ)
  have hX : 0 < X := by unfold X; positivity
  obtain ⟨r, b, hr, hrb, hmax, hdrop⟩ := exists_drop ν h hδ hX
  obtain ⟨n, hn, hmin⟩ := (Finset.Icc r b).exists_min_image (score ν δ)
    ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, hrb⟩⟩
  obtain ⟨hrn, hnb⟩ := Finset.mem_Icc.mp hn
  have hn₀ := hr.pos.trans_le hrn
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr.pos
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn₀
  refine ⟨r, n, hr, ?_, fun j hj => hmax j (hj.trans hnb), ?_⟩
  · by_contra! hsmall
    have hratio : (n : ℝ) / r ≤ H := (div_le_iff₀ hr').mpr (by exact_mod_cast hsmall)
    have hs : 0 ≤ score ν δ n := by unfold score; positivity
    apply hdrop.not_ge
    calc
      _ ≤ boxSusceptibility ν n ^ 2 / (r : ℝ) ^ (3 + 2*δ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (ν.boxSusceptibility_pos r).le
          (susceptibility_mono ν hrn) 2) (by positivity)
      _ = ((n : ℝ) / r) ^ (3 + 2*δ) * score ν δ n := by
        unfold score
        rw [Real.div_rpow hn'.le hr'.le]
        field_simp
      _ ≤ X * score ν δ n :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hratio (by positivity)) hs
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmin b (Finset.mem_Icc.mpr ⟨hrb, le_rfl⟩)) hX.le
  · intro u hru hun
    have hu := hr.pos.trans_le hru
    have hratio := susceptibility_ratio_sq_of_record (χ := boxSusceptibility ν)
      (p := 3 + 2*δ) hu hn₀ (ν.boxSusceptibility_pos u)
      (hmin u (Finset.mem_Icc.mpr ⟨hru, hun.trans hnb⟩))
    apply (div_le_iff₀ (ν.boxSusceptibility_pos u)).mp
    apply (sq_le_sq₀ (div_nonneg (ν.boxSusceptibility_pos n).le
      (ν.boxSusceptibility_pos u).le) (by positivity)).mp
    rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ) / u)]
    norm_num
    exact hratio

/-- In particular, an arbitrarily long interval follows a record. -/
theorem exists_record_interval (ν : CriticalState) (h : ¬ UniformBubble ν)
    {δ : ℝ} (hδ : 0 < δ) (H : ℕ) (hH : 0 < H) :
    ∃ r n : ℕ, IsBubbleRecord ν δ r ∧ H * r < n ∧
      ∀ u : ℕ, r ≤ u → u ≤ n → boxSusceptibility ν n ≤
        ((n : ℝ) / u) ^ ((3 + 2*δ)/2) * boxSusceptibility ν u := by
  obtain ⟨r, n, hr, hn, _, hrec⟩ := exists_record_interval_full ν h hδ H hH
  exact ⟨r, n, hr, hn, hrec⟩

end Record

end IsingI
end
