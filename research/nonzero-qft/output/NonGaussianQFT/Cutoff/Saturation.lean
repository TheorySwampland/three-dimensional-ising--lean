module

public import NonGaussianQFT.Cutoff.Basic
public import NonGaussianQFT.Annulus.MassGeometry

/-! Deterministic coverage by the selected layers. Until the target at a
site has been reached, every broad tent contributing there has a center
whose earlier prefix is still small. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

theorem layer_nonneg (ν : CriticalState) (d t N n : ℕ) (α : ℝ) (a : Site)
    (A : Finset Site) (j : ℕ) (x : Site) : 0 ≤ layer ν d t N n α a A j x :=
  cover_nonneg _ _ _ _

theorem layer_le_one (ν : CriticalState) (d t N n : ℕ) (α : ℝ) (a : Site)
    (A : Finset Site) (j : ℕ) (x : Site) : layer ν d t N n α a A j x ≤ 1 :=
  cover_le_one _ _ _ _

private theorem radius_triangle (w y x : Site) :
    latticeRadius (w - x) ≤ latticeRadius (w - y) + latticeRadius (y - x) := by
  refine Finset.sup_le fun i hi => ?_
  have h₁ : (w i - y i).natAbs ≤ latticeRadius (w - y) :=
    Finset.le_sup (f := fun j => ((w - y) j).natAbs) hi
  have h₂ : (y i - x i).natAbs ≤ latticeRadius (y - x) :=
    Finset.le_sup (f := fun j => ((y - x) j).natAbs) hi
  rw [Pi.sub_apply]
  omega

private theorem radius_symm (x w : Site) : latticeRadius (x - w) = latticeRadius (w - x) := by
  refine Finset.sup_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply]
  omega

/-- All sites that contribute to the score of a nearby point are within
the central half of a broad tent and inside the prescribed patch. -/
theorem score_le_cover (ν : CriticalState) {r s : ℕ} {a x y : Site} (A : Finset Site)
    (hr : 0 < r) (hrs : 16 * r ≤ s) (hx : x ∈ translate a (box s))
    (hy : latticeRadius (y - x) ≤ r) :
    score ν y r A ≤ cover ν r (A ∩ patch a s) x := by
  have hx' := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hx)
  have hnear (w : Site) (hw : w ∈ sites y r) : latticeRadius (w - x) ≤ 4 * r := by
    have := (radius_sites hw).2
    have htri := radius_triangle w y x
    omega
  have hpatch (w : Site) (hw : w ∈ sites y r) : w ∈ patch a s := by
    apply mem_translate.mpr
    apply mem_box_iff_latticeRadius_le.mpr
    have htri := radius_triangle w x a
    have := hnear w hw
    omega
  have he : count ν y r A = ∑ w ∈ A ∩ patch a s, weight ν y r w := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro w hw hn
    exact weight_zero_of_notMem fun h => hn (Finset.mem_inter.mpr ⟨hw, hpatch w h⟩)
  rw [score, he, cover_apply, Finset.mul_sum]
  refine min_le_min le_rfl (Finset.sum_le_sum fun w _ => ?_)
  have hχ := ν.boxSusceptibility_pos r
  by_cases hw : w ∈ sites y r
  · have hhalf : x - w ∈ box (8 * r / 2) := by
      rw [mem_box_iff_latticeRadius_le, radius_symm]
      have := hnear w hw
      omega
    calc
      _ ≤ (boxSusceptibility ν r)⁻¹ := weight_le_inv ν y r w
      _ = (64 / boxSusceptibility ν r) * (1 / 8 : ℝ)^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
        (tent_ge_on_box_half (by omega) hhalf) _) (by positivity)
  · rw [weight_zero_of_notMem hw]
    positivity

/-- Any two distinct layers are separated by at least a factor of sixteen,
also between the initial radius and the first layer. -/
theorem sixteen_mul_rad_le {d N i j : ℕ} (hd : 2 ≤ d) (t : ℕ) (hij : i < j) (hj : j ≤ N) :
    16 * rad d t N j ≤ rad d t N i := by
  have hpow : 16 ≤ d ^ (16 * (j - i)) := by
    calc
      16 = 2^4 := by norm_num
      _ ≤ d^4 := Nat.pow_le_pow_left hd _
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul_left (rad d t N j) hpow).trans_eq (rad_mul d t hij.le hj)

/-- Deleting only tent centers that are too far to affect the given point
does not change its cover. -/
private theorem cover_eq_of_near_subset (ν : CriticalState) {r : ℕ} {x : Site}
    {U K : Finset Site} (hsub : U ⊆ K)
    (hnear : ∀ w ∈ K, latticeRadius (w - x) ≤ 8 * r → w ∈ U) :
    cover ν r U x = cover ν r K x := by
  have hsum : (∑ w ∈ U, tent (8 * r) (x - w) ^ 2) =
      ∑ w ∈ K, tent (8 * r) (x - w) ^ 2 := by
    apply Finset.sum_subset hsub
    intro w hw hn
    have he : tent (8 * r) (x - w) = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hs
      have hm := mem_box_iff_latticeRadius_le.mp (support_tent_subset _ hs)
      exact hn (hnear w hw (by rwa [radius_symm] at hm))
    rw [he, zero_pow (by decide : 2 ≠ 0)]
  rw [cover_apply, cover_apply, hsum]

/-- Under a deficient final sum every layer still has its full, unfiltered
value at the point. For a center influencing layer `j`, the preceding wider
layers dominate the entire prefix used to select that center. -/
theorem layer_eq_cover_of_sum_lt (ν : CriticalState) {d t N n : ℕ} {α : ℝ}
    {a x : Site} {A : Finset Site} (hd : 2 ≤ d) (ht : 0 < t) (hα : 0 ≤ α)
    (hx : x ∈ translate a (box (rad d t N 0)))
    (hlt : (∑ j ∈ Finset.range N, layer ν d t N n α a A j x) < α * (n : ℝ))
    (j : ℕ) (hj : j < N) :
    layer ν d t N n α a A j x =
      cover ν (rad d t N (j+1)) (A ∩ patch a (rad d t N 0)) x := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    unfold layer selected
    apply cover_eq_of_near_subset ν (Finset.filter_subset _ _)
    intro w hw hdist
    refine Finset.mem_filter.mpr ⟨hw, ?_⟩
    by_cases hjn : j < n
    · exact Or.inl hjn
    right
    have hprefix : prefixScore ν d t N j w A ≤
        ∑ l ∈ Finset.range j, layer ν d t N n α a A l x := by
      refine Finset.sum_le_sum fun l hl => ?_
      have hlj := Finset.mem_range.mp hl
      have hlN := hlj.trans hj
      rw [ih l hlj hlN]
      have hscale := sixteen_mul_rad_le hd t (Nat.succ_lt_succ hlj) (Nat.succ_le_of_lt hj)
      change 16 * rad d t N (j+1) ≤ rad d t N (l+1) at hscale
      have hmax := sixteen_mul_rad_le hd t (Nat.succ_pos l) (Nat.succ_le_of_lt hlN)
      exact score_le_cover ν A (rad_pos (by omega) ht _ _) hmax hx (by omega)
    have hmono : (∑ l ∈ Finset.range j, layer ν d t N n α a A l x) ≤
        ∑ l ∈ Finset.range N, layer ν d t N n α a A l x :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
        fun _ _ _ => layer_nonneg _ _ _ _ _ _ _ _ _ _
    exact ((hprefix.trans hmono).trans_lt hlt).trans_le
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_gt hjn)) hα)

/-- A sufficient score at the point forces the selected layers to reach
the target. The test set need not contain the point itself. -/
theorem saturation (ν : CriticalState) {d t N n : ℕ} {α : ℝ} {a x : Site} {A : Finset Site}
    (hd : 2 ≤ d) (ht : 0 < t) (_hn : n ≤ N) (hα : 0 < α)
    (hx : x ∈ translate a (box (rad d t N 0)))
    (hscore : α * (n : ℝ) ≤ prefixScore ν d t N N x A) :
    α * (n : ℝ) ≤ ∑ j ∈ Finset.range N, layer ν d t N n α a A j x := by
  by_contra! hlt
  refine (not_le_of_gt hlt) (hscore.trans ?_)
  refine Finset.sum_le_sum fun j hj => ?_
  have hjN := Finset.mem_range.mp hj
  rw [layer_eq_cover_of_sum_lt ν hd ht hα.le hx hlt j hjN]
  exact score_le_cover ν A (rad_pos (by omega) ht _ _)
    (sixteen_mul_rad_le hd t (Nat.succ_pos j) (Nat.succ_le_of_lt hjN)) hx (by simp [latticeRadius])

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
