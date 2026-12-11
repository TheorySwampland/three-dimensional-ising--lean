module

public import NonGaussianQFT.Annulus.Basic
public import NonGaussianQFT.Lattice
import NonGaussianQFT.RecordScale

/-! Record minima of the susceptibility normalized by a power just above
the square root of volume. The absence of a supervolume exponent supplies
arbitrarily late minima, even when the exponent is chosen after the scale ratio.
-/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Filter Topology

/-- Choose a small positive exponent so that the cost of a single scale step
is arbitrarily close to one. -/
theorem exists_low_exponent {d L : ℝ} (hd : 0 < d) (hL : 1 < L) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/4 ∧ d ^ (16 * ε) ≤ L := by
  have hc : Continuous (fun ε : ℝ => d ^ (16 * ε)) :=
    (Real.continuous_const_rpow hd.ne').comp (continuous_const.mul continuous_id)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, d ^ (16 * ε) < L :=
    (tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)).eventually
      (gt_mem_nhds (by simpa using hL))
  have hu : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < 1/4 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  obtain ⟨ε, hε, hε', hpow⟩ :=
    ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and (hu.and he)).exists
  exact ⟨ε, hε, hε', hpow.le⟩

/-- A positive lower bound at the larger exponent would produce an unbounded
ratio at a smaller exponent, by gaining the factor `n^ε`. -/
private theorem exists_small_ratio (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {c : ℝ} (hc : 0 < c) :
    ∃ n : ℕ, 0 < n ∧ boxSusceptibility ν n ^ 2 / (n : ℝ) ^ (3 + 2*ε) < c := by
  by_contra! hlow
  refine h ⟨ε, hε, hε', ?_⟩
  intro B
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (eventually_gt_atTop (B / c)))).exists
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨n, ?_⟩
  calc
    _ < (n : ℝ)^ε * c := (div_lt_iff₀ hc).mp hn'
    _ ≤ (n : ℝ)^ε * (boxSusceptibility ν n ^ 2 / (n : ℝ) ^ (3 + 2*ε)) :=
      mul_le_mul_of_nonneg_left (hlow n hn) (by positivity)
    _ = _ := by
      rw [show 3 + 2*ε = (3 + ε) + ε by ring, Real.rpow_add hn₀]
      field_simp

/-- At arbitrarily large positive radii, the susceptibility is no larger
than each earlier value times a power of the radius ratio. -/
theorem exists_susceptibility_low (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) {b : ℕ} (hb : 0 < b) :
    ∃ n : ℕ, b < n ∧ ∀ r : ℕ, 0 < r → r ≤ n →
      boxSusceptibility ν n ≤ ((n : ℝ) / r) ^ ((3 + 2*ε)/2) * boxSusceptibility ν r := by
  let f (n : ℕ) := boxSusceptibility ν n ^ 2 / (n : ℝ) ^ (3 + 2*ε)
  obtain ⟨i, hi, hi'⟩ := (Finset.Icc 1 b).exists_min_image f
    ⟨b, Finset.mem_Icc.mpr ⟨hb, le_rfl⟩⟩
  have hi₀ : 0 < i := (Finset.mem_Icc.mp hi).1
  have hfi : 0 < f i := div_pos (sq_pos_of_pos (ν.boxSusceptibility_pos i))
    (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi₀) _)
  obtain ⟨t, ht, hti⟩ := exists_small_ratio ν h hε hε' hfi
  obtain ⟨n, hn, hn'⟩ := (Finset.Icc 1 t).exists_min_image f
    ⟨t, Finset.mem_Icc.mpr ⟨ht, le_rfl⟩⟩
  obtain ⟨hn₀, hnt⟩ := Finset.mem_Icc.mp hn
  have hbn : b < n := by
    by_contra! hne
    have hni := hi' n (Finset.mem_Icc.mpr ⟨hn₀, hne⟩)
    exact hti.not_ge (hni.trans (hn' t (Finset.mem_Icc.mpr ⟨ht, le_rfl⟩)))
  refine ⟨n, hbn, ?_⟩
  intro r hr hrn
  have hnpos : 0 < n := hn₀
  have hratio := susceptibility_ratio_sq_of_record (χ := boxSusceptibility ν)
    (p := 3 + 2*ε) hr hnpos (ν.boxSusceptibility_pos r)
    (hn' r (Finset.mem_Icc.mpr ⟨hr, hrn.trans hnt⟩))
  apply (div_le_iff₀ (ν.boxSusceptibility_pos r)).mp
  apply (sq_le_sq₀ (div_nonneg (ν.boxSusceptibility_pos n).le
    (ν.boxSusceptibility_pos r).le) (by positivity)).mp
  rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ (n : ℝ) / r)]
  norm_num
  exact hratio

/-- Truncate to the leading digit of `n / m^4` in base `d^16`. Keeping this
digit limits the rounding loss to a factor two uniformly in the base. -/
theorem exists_leading_rad {d m n n₀ : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (hn : (d^16)^n₀ * m^4 ≤ n) :
    ∃ t N : ℕ, 0 < t ∧ t < d^16 ∧ n₀ ≤ N ∧
      rad d t N 0 * m^4 ≤ n ∧ n < 2 * rad d t N 0 * m^4 := by
  let b := d^16
  let w := n / m^4
  have hb : 1 < b := one_lt_pow₀ (show 1 < d from hd) (by decide)
  have hm₄ : 0 < m^4 := pow_pos hm _
  have hw : b^n₀ ≤ w := (Nat.le_div_iff_mul_le hm₄).mpr hn
  have hw₀ : 0 < w := (pow_pos (by omega : 0 < b) n₀).trans_le hw
  let N := Nat.log b w
  let t := w / b^N
  have hN : n₀ ≤ N := Nat.le_log_of_pow_le hb hw
  have hpow : 0 < b^N := pow_pos (by omega) _
  have ht : 0 < t := Nat.div_pos (Nat.pow_log_le_self b hw₀.ne') hpow
  have ht' : t < b := by
    apply (Nat.div_lt_iff_lt_mul hpow).mpr
    rw [mul_comm, ← pow_succ]
    exact Nat.lt_pow_succ_log_self hb w
  have he : rad d t N 0 = t * b^N := by rw [rad, Nat.sub_zero, pow_mul]
  refine ⟨t, N, ht, ht', hN, ?_, ?_⟩
  · rw [he]
    exact (Nat.le_div_iff_mul_le hm₄).mp (Nat.div_mul_le_self _ _)
  · rw [he]
    apply (Nat.div_lt_iff_lt_mul hm₄).mp
    have hround : w < t * b^N + b^N := Nat.lt_div_mul_add hpow
    have hlower : b^N ≤ t * b^N := Nat.le_mul_of_pos_left _ ht
    change w < 2 * (t * b^N)
    omega

/-- An even base makes the outer radius even as soon as the chain has a step. -/
theorem rad_zero_even {d t N : ℕ} (hd : Even d) (hN : 0 < N) :
    Even (rad d t N 0) :=
  (hd.pow_of_ne_zero (by omega : 16 * (N - 0) ≠ 0)).mul_left t

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
