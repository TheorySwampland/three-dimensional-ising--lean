module

public import NonGaussianQFT.Energy.Covariance
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Displacement sums of a box-supported profile. At a short displacement
the error in replacing its autocorrelation by its square norm is quadratic
in the variation of the profile. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Collect the two-site sum by its displacement. Zero extension of the
profile accounts for every boundary term in the finite boxes. -/
theorem sum_pair_eq_sum_dot_shift {m : ℕ} {f : Profile} (hs : f.support ⊆ box m)
    (K : Site → ℝ) :
    (∑ i ∈ box m, ∑ j ∈ box m, f i * f j * K (j - i)) =
      ∑ z ∈ box (2*m), K z * dot f (shift z f) := by
  have hd (z : Site) : dot f (shift z f) = ∑ j ∈ box m, f j * f (j - z) := by
    simp only [dot_eq, shift_apply]
    exact Finset.sum_subset hs fun j _ hj => by rw [Finsupp.notMem_support_iff.mp hj, zero_mul]
  rw [Finset.sum_comm]
  simp_rw [hd, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  let A := (box m).image fun i => j - i
  have hA : A ⊆ box (2*m) := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.sub_apply, Nat.cast_mul,
      Nat.cast_ofNat] at hi hj ⊢
    intro k
    have := hi k
    have := hj k
    omega
  calc
    _ = ∑ z ∈ A, K z * (f j * f (j - z)) := by
      unfold A
      rw [Finset.sum_image (by intro a _ b _ h; simpa using h)]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_sub_cancel]; ring
    _ = _ := by
      refine Finset.sum_subset hA fun z _ hz => ?_
      have he : f (j - z) = 0 := Finsupp.notMem_support_iff.mp fun h =>
        hz (Finset.mem_image.mpr ⟨j - z, hs h, sub_sub_cancel j z⟩)
      rw [he, mul_zero, mul_zero]

private theorem abs_dot_le_card {f g : Profile} {a : ℝ} (hf : ∀ x, |f x| ≤ a)
    (hg : ∀ x, |g x| ≤ a) : |dot f g| ≤ f.support.card * a^2 := by
  rw [dot_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x ∈ f.support, a^2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [abs_mul, pow_two]
      exact mul_le_mul (hf x) (hg x) (abs_nonneg _) ((abs_nonneg _).trans (hf x))
    _ = _ := by simp

/-- The loss in autocorrelation equals half the square norm of the difference.
Both translates have the same support cardinality. -/
theorem abs_dot_shift_sub_le (f : Profile) (z : Site) {δ : ℝ}
    (hδ : ∀ x, |f x - f (x - z)| ≤ δ) :
    |dot f (shift z f) - dot f f| ≤ f.support.card * δ^2 := by
  let d := f - shift z f
  have hd (x : Site) : |d x| ≤ δ := by simpa only [d, Finsupp.sub_apply, shift_apply] using hδ x
  have hc : (d.support.card : ℝ) ≤ 2 * f.support.card := by
    have h := (Finset.card_le_card (show d.support ⊆ f.support ∪ (shift z f).support from
      Finsupp.support_sub)).trans (Finset.card_union_le _ _)
    rw [support_shift, Finset.card_map, ← two_mul] at h
    exact_mod_cast h
  have he : dot f (shift z f) - dot f f = -(dot d d) / 2 := by
    simp only [d, map_sub, LinearMap.sub_apply, dot_shift, dot_symm (shift z f) f]
    ring
  rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ (d.support.card : ℝ) * δ^2 := abs_dot_le_card hd hd
    _ ≤ (2 * f.support.card : ℝ) * δ^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ = _ := by ring

private theorem abs_sum_le_card_mul {S : Finset Site} {F : Site → ℝ} {B : ℝ}
    (h : ∀ z ∈ S, |F z| ≤ B) : |∑ z ∈ S, F z| ≤ S.card * B := by
  apply (Finset.abs_sum_le_sum_abs F S).trans
  simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S (fun z => |F z|) B h

/-- A kernel bounded by `A` on nearby cells and by `ε` elsewhere costs at most
order `m A + m⁶ ε` after replacing each nearby autocorrelation by the square
norm. The factor `125 * 27 * 36` comes from the two box volumes and the squared
variation bound. -/
theorem abs_sum_pair_sub_trace_le {m : ℕ} (hm : 0 < m) {f : Profile}
    (hs : f.support ⊆ box m) (hf : ∀ x, |f x| ≤ 1)
    (hlip : ∀ z ∈ box 2, ∀ x, |f x - f (x - z)| ≤ 6 / (m : ℝ))
    {K : Site → ℝ} {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (hnear : ∀ z ∈ box 2, |K z| ≤ A)
    (hfar : ∀ z ∈ box (2*m), z ∉ box 2 → |K z| ≤ ε) :
    |(∑ i ∈ box m, ∑ j ∈ box m, f i * f j * K (j - i)) -
      (∑ z ∈ box 2, K z) * dot f f| ≤
        (125 * 27 * 36) * ((m : ℝ) * A + (m : ℝ)^6 * ε) := by
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hm₀ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hc : (f.support.card : ℝ) ≤ 27 * (m : ℝ)^3 := by
    calc
      _ ≤ ((box m).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hs)
      _ = (2 * (m : ℝ) + 1)^3 := box_card_cast m
      _ ≤ (3 * (m : ℝ))^3 := by gcongr; linarith
      _ = _ := by ring
  let R := box (2*m) \ box 2
  have hR : (R.card : ℝ) ≤ 125 * (m : ℝ)^3 := by
    calc
      _ ≤ ((box (2*m)).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)
      _ = (2 * ((2*m : ℕ) : ℝ) + 1)^3 := box_card_cast _
      _ ≤ (5 * (m : ℝ))^3 := by push_cast; gcongr; linarith
      _ = _ := by ring
  have htail : |∑ z ∈ R, K z * dot f (shift z f)| ≤
      (125 * 27) * ((m : ℝ)^6 * ε) := by
    calc
      _ ≤ R.card * (ε * (27 * (m : ℝ)^3)) := by
        refine abs_sum_le_card_mul fun z hz => ?_
        obtain ⟨hz₁, hz₂⟩ := Finset.mem_sdiff.mp hz
        have hb : |dot f (shift z f)| ≤ (f.support.card : ℝ) := by
          simpa using abs_dot_le_card hf (g := shift z f) (fun x => by
            rw [shift_apply]; exact hf _)
        rw [abs_mul]
        exact mul_le_mul (hfar z hz₁ hz₂) (hb.trans hc) (abs_nonneg _) hε
      _ ≤ (125 * (m : ℝ)^3) * (ε * (27 * (m : ℝ)^3)) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      _ = _ := by ring
  have hlocal : |∑ z ∈ box 2, K z * (dot f (shift z f) - dot f f)| ≤
      (125 * 27 * 36) * ((m : ℝ) * A) := by
    calc
      _ ≤ ((box 2).card : ℝ) * (A * (27 * (m : ℝ)^3 * (6 / (m : ℝ))^2)) := by
        refine abs_sum_le_card_mul fun z hz => ?_
        rw [abs_mul]
        exact mul_le_mul (hnear z hz) ((abs_dot_shift_sub_le f z (hlip z hz)).trans
          (mul_le_mul_of_nonneg_right hc (sq_nonneg _))) (abs_nonneg _) hA
      _ = _ := by rw [box_card_cast]; push_cast; field_simp; ring
  have hsub : box 2 ⊆ box (2*m) := by
    intro z hz
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    intro i
    have := hz i
    omega
  rw [sum_pair_eq_sum_dot_shift hs, ← Finset.sum_sdiff hsub, add_sub_assoc, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  refine (abs_add_le _ _).trans ((add_le_add htail hlocal).trans ?_)
  linarith only [mul_nonneg (pow_nonneg hm₀.le 6) hε]

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice
end
