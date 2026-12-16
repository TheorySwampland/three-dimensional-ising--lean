module

public import IsingI.Barrier.Compensation
import IsingI.Barrier.Response
import IsingI.Barrier.Tangent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cost of a finite patch cover of a separator. -/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V]

/-- If the whole interval of smaller fields obeys the pressure bound,
the large branch is impossible. It suffices to test the endpoint and
the field with total mass exactly the inverse square root of q. -/
private theorem mass_le_of_log {s M q : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (hq : 0 < q)
    (hsmall : 2 * M < Real.sqrt q * Real.log (3 / 2))
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      Real.log (1 + q * (t * s)^2 / 2) ≤ 2 * M * (t * s)) :
    s ≤ 16 * M / q := by
  rcases hs.eq_or_lt with hzero | hs'
  · rw [← hzero]
    positivity
  have hroot := Real.sqrt_pos.mpr hq
  have hbranch : s < 1 / Real.sqrt q := by
    by_contra! hlarge
    have ht := h ((1 / Real.sqrt q) / s) (by positivity) ((div_le_one hs').mpr hlarge)
    have hi : q * (1 / Real.sqrt q)^2 = 1 := by
      rw [div_pow, Real.sq_sqrt hq.le]
      field_simp
    rw [div_mul_cancel₀ _ hs'.ne', hi, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num] at ht
    have hlt := mul_lt_mul_of_pos_right hsmall (one_div_pos.mpr hroot)
    rw [mul_comm (Real.sqrt q), mul_assoc _ (Real.sqrt q), mul_one_div_cancel hroot.ne', mul_one] at hlt
    exact hlt.not_ge ht
  have hu : q * s^2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (mul_nonneg hs hroot.le) ((lt_div_iff₀ hroot).mp hbranch).le 2
    rw [mul_pow, Real.sq_sqrt hq.le, one_pow, mul_comm] at hsq
    exact hsq
  have hfull := h 1 zero_le_one le_rfl
  rw [one_mul] at hfull
  have hlog : q * s^2 / 8 ≤ Real.log (1 + q * s^2 / 2) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (by positivity))
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0 ≤ q * s^2 by positivity) (sub_nonneg.mpr hu),
      show 0 ≤ q * s^2 by positivity]
  apply (le_div_iff₀ hq).mpr
  apply (mul_le_mul_iff_left₀ hs').mp
  nlinarith only [hlog.trans hfull]

/-- Restrict the field to one patch. The zero-field second moment sees
the square of its entire mass, including the diagonal terms. -/
private theorem patch_pair_le {J : V → V → ℝ} {S : Set V} {w : V → ℝ} {q : ℝ}
    (hw : 0 ≤ w) (hs : ∀ x, 0 < w x → x ∈ S)
    (hq : ∀ x ∈ S, ∀ y ∈ S, q ≤ correlation J 0 x y) :
    q * (∑ i, w i)^2 ≤ pair J w w := by
  rw [pair, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases (show 0 ≤ w x from hw x).eq_or_lt with hx | hx
  · simp [← hx]
  rcases (show 0 ≤ w y from hw y).eq_or_lt with hy | hy
  · simp [← hy]
  rw [mul_comm q]
  exact mul_le_mul_of_nonneg_left (hq x (hs x hx) y (hs y hy)) (by positivity)

/-- A nonnegative compensating field whose active sites have small mean
has controlled total strength on each patch of high correlation. -/
private theorem patch_mass_le {J : V → V → ℝ} {S : Set V} {b : V → ℝ} {M q : ℝ}
    (hJ : ∀ i j, 0 ≤ J i j) (hb : 0 ≤ b)
    (hm : ∀ x, 0 < b x → mean J b x ≤ 2 * M)
    (hq : ∀ x ∈ S, ∀ y ∈ S, q ≤ correlation J 0 x y)
    (hq0 : 0 < q) (hM : 0 ≤ M) (hsmall : 2 * M < Real.sqrt q * Real.log (3 / 2)) :
    (∑ x, S.indicator b x) ≤ 16 * M / q := by
  have ha (x : V) : 0 ≤ S.indicator b x ∧ S.indicator b x ≤ b x := by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact ⟨hb x, le_rfl⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, hb x⟩
  apply mass_le_of_log (Finset.sum_nonneg fun x _ => (ha x).1) hM hq0 hsmall
  intro t ht ht'
  let w := fun x => t * S.indicator b x
  have hw : 0 ≤ w := fun x => mul_nonneg ht (ha x).1
  have hwb : w ≤ b := fun x =>
    (mul_le_of_le_one_left (ha x).1 ht').trans (ha x).2
  have hs (x) (hx : 0 < w x) : x ∈ S := by
    by_contra hn
    simp [w, Set.indicator_of_notMem hn] at hx
  rw [Finset.mul_sum]
  have hlo : Real.log (1 + q * (∑ x, w x)^2 / 2) ≤ P J w := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    refine le_trans ?_ (one_add_half_pair_le_exp_P J w)
    exact add_le_add_right (div_le_div_of_nonneg_right
      (patch_pair_le hw hs hq) (by norm_num)) _
  refine hlo.trans ?_
  have htan := tangent J w 0
  rw [P_zero] at htan
  simp only [Pi.zero_apply, zero_sub, neg_mul, Finset.sum_neg_distrib] at htan
  refine le_trans (show P J w ≤ ∑ x, w x * mean J w x by linarith only [htan]) ?_
  change (∑ x, w x * mean J w x) ≤ 2 * M * ∑ x, w x
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rcases (show 0 ≤ w x from hw x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [mul_comm (2 * M)]
  exact mul_le_mul_of_nonneg_left ((mean_mono J hJ w b hwb x).trans
    (hm x (hx.trans_le (hwb x)))) hx.le

/-- Patches need only cover the separator. Overlaps count additional
nonnegative contributions and hence preserve the upper bound. -/
theorem patch_bound_of_compensation {ι : Type*} {J : V → V → ℝ} {F : Set V}
    {u v : V → ℝ} {q M : ℝ} {T : Finset ι} {patch : ι → Set V}
    (hJ : ∀ i j, 0 ≤ J i j)
    (hc : ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      P J (u + v - b) ≤ P J u + P J v ∧
      (∀ i, 0 < b i → mean J b i ≤ 2 * mean J (u + v) i) ∧
      P J (u + v) - P J (u + v - b) ≤ ∑ i, b i * mean J (u + v) i)
    (hcover : F ⊆ ⋃ i ∈ T, patch i)
    (hq : ∀ i ∈ T, ∀ x ∈ patch i, ∀ y ∈ patch i, q ≤ correlation J 0 x y)
    (hm : ∀ x ∈ F, mean J (u + v) x ≤ M) (hq0 : 0 < q) (hM : 0 ≤ M)
    (hsmall : 2 * M < Real.sqrt q * Real.log (3 / 2)) :
    P J (u + v) - P J u - P J v ≤ 16 * T.card * M^2 / q := by
  obtain ⟨b, hb, hF, hsep, hact, hcost⟩ := hc
  have hmem (x) (hx : 0 < b x) : x ∈ F := by
    by_contra hn
    exact hx.ne' (hF x hn)
  have hbmean (x) (hx : 0 < b x) : mean J b x ≤ 2 * M :=
    (hact x hx).trans (mul_le_mul_of_nonneg_left (hm x (hmem x hx)) (by norm_num))
  have htotal : (∑ x, b x) ≤ ∑ i ∈ T, ∑ x, (patch i).indicator b x := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    have hnonneg (i) (_ : i ∈ T) : 0 ≤ (patch i).indicator b x := by
      by_cases hx : x ∈ patch i
      · rw [Set.indicator_of_mem hx]
        exact hb x
      · rw [Set.indicator_of_notMem hx]
    rcases (show 0 ≤ b x from hb x).eq_or_lt with hx | hx
    · exact hx.symm.le.trans (Finset.sum_nonneg hnonneg)
    obtain ⟨i, hi, hx'⟩ := Set.mem_iUnion₂.mp (hcover (hmem x hx))
    exact (Set.indicator_of_mem hx' b).symm.le.trans (Finset.single_le_sum hnonneg hi)
  calc
    _ ≤ P J (u + v) - P J (u + v - b) := by linarith only [hsep]
    _ ≤ ∑ x, b x * mean J (u + v) x := hcost
    _ ≤ (∑ x, b x) * M := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rcases (show 0 ≤ b x from hb x).eq_or_lt with hx | hx
      · simp [← hx]
      exact mul_le_mul_of_nonneg_left (hm x (hmem x hx)) hx.le
    _ ≤ (∑ _i ∈ T, 16 * M / q) * M :=
      mul_le_mul_of_nonneg_right (htotal.trans (Finset.sum_le_sum fun i hi =>
        patch_mass_le hJ hb hbmean (hq i hi) hq0 hM hsmall)) hM
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A separator covered by finitely many high-correlation patches has
interaction pressure bounded by a constant times the number of patches. -/
theorem patch_bound {ι : Type*} {J : V → V → ℝ} {F : Set V}
    {u v : V → ℝ} {q M : ℝ} {T : Finset ι} {patch : ι → Set V}
    (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : Separates J F u v)
    (hcover : F ⊆ ⋃ i ∈ T, patch i)
    (hq : ∀ i ∈ T, ∀ x ∈ patch i, ∀ y ∈ patch i, q ≤ correlation J 0 x y)
    (hm : ∀ x ∈ F, mean J (u + v) x ≤ M) (hq0 : 0 < q) (hM : 0 ≤ M)
    (hsmall : 2 * M < Real.sqrt q * Real.log (3 / 2)) :
    P J (u + v) - P J u - P J v ≤ 16 * T.card * M^2 / q :=
  patch_bound_of_compensation hJ (compensation hJ hu hv hs) hcover hq hm hq0 hM hsmall

end IsingI.Barrier
end
