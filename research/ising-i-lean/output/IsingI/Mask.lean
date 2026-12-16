module

public import NonGaussianQFT.Energy.TentCost
import NonGaussianQFT.Energy.Covariance
import NonGaussianQFT.Grid.Basic
import NonzeroQFT.AtlasUpperCubeGeometry
import NonzeroQFT.BalancedSusceptibility

/-! A lattice cutoff for the last layer of the tent correction. Taking
a maximum keeps the edge slope independent of the overlap of bad boxes. -/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Lattice

/-- Maximum of flat-topped pyramids of integer height r, normalized to one.
The empty family has height zero. -/
def boxMask (r : ℕ) (B : Finset Site) (x : Site) : ℝ :=
  ((B.sup fun o => min r (2 * r - latticeRadius (x - o)) : ℕ) : ℝ) / r

theorem boxMask_bounds {r : ℕ} (hr : 0 < r) (B : Finset Site) (x : Site) :
    0 ≤ boxMask r B x ∧ boxMask r B x ≤ 1 := by
  unfold boxMask
  refine ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hr)).mpr ?_⟩
  exact Nat.cast_le.mpr (Finset.sup_le fun _ _ => min_le_left _ _)

theorem boxMask_eq_one {r : ℕ} (hr : 0 < r) {B : Finset Site} {x o : Site}
    (ho : o ∈ B) (hx : x - o ∈ box r) : boxMask r B x = 1 := by
  apply le_antisymm (boxMask_bounds hr B x).2
  rw [boxMask, one_le_div (Nat.cast_pos.mpr hr)]
  apply Nat.cast_le.mpr
  apply Finset.le_sup_of_le ho
  have h := mem_box_iff_latticeRadius_le.mp hx
  omega

/-- Nonzero values lie in the open double boxes. Their edge differences
are therefore supported in the closed double boxes. -/
theorem boxMask_ne_zero {r : ℕ} {B : Finset Site} {x : Site}
    (hx : boxMask r B x ≠ 0) : ∃ o ∈ B, latticeRadius (x - o) < 2 * r := by
  have h : 0 < B.sup (fun o => min r (2 * r - latticeRadius (x - o))) := by
    apply Nat.pos_of_ne_zero
    intro he
    exact hx (by rw [boxMask, he, Nat.cast_zero, zero_div])
  obtain ⟨o, ho, hx'⟩ := Finset.lt_sup_iff.mp h
  exact ⟨o, ho, by omega⟩

private theorem radius_step (x o : Site) (i : Fin 3) :
    latticeRadius (x - Pi.single i 1 - o) ≤ latticeRadius (x - o) + 1 ∧
    latticeRadius (x - o) ≤ latticeRadius (x - Pi.single i 1 - o) + 1 := by
  have hl (z : Site) (j : Fin 3) : (z j).natAbs ≤ latticeRadius z :=
    Finset.le_sup (f := fun k => (z k).natAbs) (Finset.mem_univ j)
  constructor
  · refine Finset.sup_le fun j _ => ?_
    have h := hl (x - o) j
    by_cases hj : j = i
    · subst j
      simp only [Pi.sub_apply, Pi.single_eq_same] at h ⊢
      omega
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero] at h ⊢
      omega
  · refine Finset.sup_le fun j _ => ?_
    have h := hl (x - Pi.single i 1 - o) j
    by_cases hj : j = i
    · subst j
      simp only [Pi.sub_apply, Pi.single_eq_same] at h ⊢
      omega
    · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero] at h ⊢
      omega

private theorem boxMask_sub_le {r : ℕ} (hr : 0 < r) (B : Finset Site) {x y : Site}
    (hxy : ∀ o, latticeRadius (y - o) ≤ latticeRadius (x - o) + 1) :
    boxMask r B x - boxMask r B y ≤ 1 / (r : ℝ) := by
  rw [boxMask, boxMask, ← sub_div, div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hr),
    sub_le_iff_le_add]
  norm_cast
  refine Finset.sup_le fun o ho => ?_
  have h := Finset.le_sup (f := fun b => min r (2 * r - latticeRadius (y - b))) ho
  have := hxy o
  omega

theorem boxMask_step {r : ℕ} (hr : 0 < r) (B : Finset Site) (i : Fin 3) (x : Site) :
    |boxMask r B (x - Pi.single i 1) - boxMask r B x| ≤ 1 / (r : ℝ) :=
  abs_sub_le_iff.mpr ⟨boxMask_sub_le hr B (fun o => (radius_step x o i).2),
    boxMask_sub_le hr B (fun o => (radius_step x o i).1)⟩

/-- Multiply the unfilled profile by the cutoff, retaining finite support. -/
def maskedResidual (r : ℕ) (B : Finset Site) (v F : Profile) : Profile :=
  Finsupp.onFinset (v - F).support (fun x => (v x - F x) * boxMask r B x)
    fun _ hx => Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx)

@[simp] theorem maskedResidual_apply (r : ℕ) (B : Finset Site) (v F : Profile) (x : Site) :
    maskedResidual r B v F x = (v x - F x) * boxMask r B x := rfl

/-- The final approximation vanishes on all prescribed sites while staying
inside the original tent. -/
theorem support_sub_maskedResidual {r : ℕ} (hr : 0 < r) {v F : Profile} {B A : Finset Site}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ v x)
    (hcover : ∀ x ∈ A, x ∈ v.support → F x ≠ v x → ∃ o ∈ B, x - o ∈ box r) :
    (v - F - maskedResidual r B v F).support ⊆ v.support \ A := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.sub_apply, maskedResidual_apply] at hx
  have hne : F x ≠ v x := fun he => hx (by rw [he, sub_self, zero_mul, sub_zero])
  have hv : x ∈ v.support := by
    refine Finsupp.mem_support_iff.mpr fun hz => hne (le_antisymm (hF x).2 ?_)
    rw [hz]
    exact (hF x).1
  refine Finset.mem_sdiff.mpr ⟨hv, fun ha => ?_⟩
  obtain ⟨o, ho, hxo⟩ := hcover x ha hv hne
  exact hx (by rw [boxMask_eq_one hr ho hxo, mul_one, sub_self])

namespace Mask

private def region (r : ℕ) (B : Finset Site) : Finset Site :=
  B.biUnion fun o => Grid.translate o (box (2 * r))

private theorem card_region {r : ℕ} (hr : 0 < r) (B : Finset Site) :
    ((region r B).card : ℝ) ≤ 125 * (r : ℝ)^3 * B.card := by
  have hcard : (region r B).card ≤ B.card * (box (2 * r)).card :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => (Finset.card_map _).le
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [Nat.cast_mul, box_card_cast, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
    show (125 : ℝ) = 5^3 by norm_num, ← mul_pow]
  have : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  gcongr
  linarith

private theorem mask_location {r : ℕ} {B : Finset Site} {v F : Profile} {x : Site}
    (hx : maskedResidual r B v F x ≠ 0) : ∃ o ∈ B, latticeRadius (x - o) < 2 * r :=
  boxMask_ne_zero (right_ne_zero_of_mul hx)

private theorem support_maskedResidual (r : ℕ) (B : Finset Site) (v F : Profile) :
    (maskedResidual r B v F).support ⊆ region r B := by
  intro x hx
  obtain ⟨o, ho, h⟩ := mask_location (Finsupp.mem_support_iff.mp hx)
  exact Finset.mem_biUnion.mpr ⟨o, ho, Grid.mem_translate.mpr
    (mem_box_iff_latticeRadius_le.mpr h.le)⟩

private def step (i : Fin 3) (u : Profile) := shift (Pi.single i 1) u - u

private theorem support_step (i : Fin 3) (r : ℕ) (B : Finset Site) (v F : Profile) :
    (step i (maskedResidual r B v F)).support ⊆ region r B := by
  intro x hx
  rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hs | hs
  · rw [Finsupp.mem_support_iff, shift_apply] at hs
    obtain ⟨o, ho, h⟩ := mask_location hs
    exact Finset.mem_biUnion.mpr ⟨o, ho, Grid.mem_translate.mpr
      (mem_box_iff_latticeRadius_le.mpr ((radius_step x o i).2.trans h))⟩
  · exact support_maskedResidual r B v F hs

private theorem partial_dot_le (u : Profile) (S : Finset Site) :
    (∑ x ∈ S, u x ^ 2) ≤ dot u u := by
  simp only [dot_eq, ← pow_two]
  calc
    _ ≤ ∑ x ∈ S ∪ u.support, u x ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
    _ = _ := (Finset.sum_subset Finset.subset_union_right fun x _ hx => by
      rw [Finsupp.notMem_support_iff.mp hx, zero_pow (by decide : 2 ≠ 0)]).symm

private theorem residual_bound {s : ℕ} {a : Site} {F : Profile}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ shift a (tent s) x) (x : Site) :
    |shift a (tent s) x - F x| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr (hF x).2)]
  refine (sub_le_self _ (hF x).1).trans ?_
  rw [shift_apply]
  exact tent_le_one _ _

private theorem dot_masked_le {r s : ℕ} (hr : 0 < r) {a : Site} {F : Profile}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ shift a (tent s) x) (B : Finset Site) :
    let g := maskedResidual r B (shift a (tent s)) F
    dot g g ≤ ((region r B).card : ℝ) := by
  intro g
  rw [dot_eq]
  calc
    _ ≤ ∑ _x ∈ g.support, (1 : ℝ) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hg : |g x| ≤ 1 := by
        rw [show g x = _ from maskedResidual_apply _ _ _ _ x, abs_mul,
          abs_of_nonneg (boxMask_bounds hr B x).1]
        exact (mul_le_of_le_one_left (boxMask_bounds hr B x).1 (residual_bound hF x)).trans
          (boxMask_bounds hr B x).2
      rw [← sq]
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hg 2
    _ = (g.support.card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card (support_maskedResidual _ _ _ _))

/-- Expand the product difference before squaring. The two Lipschitz
terms together cost at most 2/r. The fill contributes its own difference. -/
private theorem slope_sq {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) {a : Site} {F : Profile}
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ shift a (tent s) x)
    (B : Finset Site) (i : Fin 3) (x : Site) :
    (step i (maskedResidual r B (shift a (tent s)) F) x)^2 ≤
      2 * (2 / (r : ℝ))^2 + 2 * (step i F x)^2 := by
  let y := x - Pi.single i (1 : ℤ)
  let v := shift a (tent s)
  let b := boxMask r B
  have hv : |v y - v x| ≤ 1 / (r : ℝ) := by
    simp only [v, y, shift_apply]
    rw [sub_right_comm]
    exact (abs_tent_step_le (hr.trans_le hrs) i (x - a)).trans
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hrs))
  have hb : |b x| ≤ 1 := by
    rw [abs_of_nonneg (boxMask_bounds hr B x).1]
    exact (boxMask_bounds hr B x).2
  have hd : |(v y - F y) * (b y - b x) + (v y - v x) * b x| ≤ 2 / (r : ℝ) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h₁ := (mul_le_of_le_one_left (abs_nonneg (b y - b x))
      (residual_bound hF y)).trans (boxMask_step hr B i x)
    have h₂ := (mul_le_of_le_one_right (abs_nonneg (v y - v x)) hb).trans hv
    exact (add_le_add h₁ h₂).trans_eq (by ring)
  have he : step i (maskedResidual r B v F) x =
      ((v y - F y) * (b y - b x) + (v y - v x) * b x) + -(step i F x * b x) := by
    simp only [step, Finsupp.sub_apply, shift_apply, maskedResidual_apply, b, y]
    ring
  rw [he]
  refine add_sq_le.trans ?_
  rw [neg_sq, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hd.trans (le_abs_self _)))
    (by norm_num)) (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [sq_le_sq, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hb

private theorem gradient_masked_le {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) {a : Site}
    {F : Profile} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ shift a (tent s) x) (B : Finset Site) :
    gradientSq (maskedResidual r B (shift a (tent s)) F) ≤
      ((region r B).card : ℝ) * (6 * (2 / (r : ℝ))^2) + 2 * gradientSq F := by
  let g := maskedResidual r B (shift a (tent s)) F
  let C := 2 * (2 / (r : ℝ))^2
  have hstep (i : Fin 3) : dot (step i g) (step i g) ≤
      ((region r B).card : ℝ) * C + 2 * dot (step i F) (step i F) := by
    rw [dot_eq]
    calc
      _ ≤ ∑ x ∈ (step i g).support, (C + 2 * (step i F x)^2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← sq]
        exact slope_sq hr hrs hF B i x
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (support_step i r B _ _)))
          (by unfold C; positivity))
          (mul_le_mul_of_nonneg_left (partial_dot_le _ _) (by norm_num))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hstep i)).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, gradientSq, step, C]
  ring

end Mask

open Mask in
/-- The last correction costs a constant per unit volume of the doubled
boxes, plus the Dirichlet cost of the fill at scale r. -/
theorem cost_maskedResidual_le {r s : ℕ} (hr : 0 < r) (hrs : r ≤ s) {a : Site}
    {F : Profile} (hF : ∀ x, 0 ≤ F x ∧ F x ≤ shift a (tent s) x) (B : Finset Site) :
    cost r (maskedResidual r B (shift a (tent s)) F) ≤
      3125 * (r : ℝ)^3 * B.card + 2 * (r : ℝ)^2 * gradientSq F := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  unfold cost
  refine (add_le_add (dot_masked_le hr hF B) (mul_le_mul_of_nonneg_left
    (gradient_masked_le hr hrs hF B) (sq_nonneg (r : ℝ)))).trans ?_
  calc
    _ = 25 * ((region r B).card : ℝ) + 2 * (r : ℝ)^2 * gradientSq F := by
      field_simp
      ring
    _ ≤ _ := by linarith only [card_region hr B]

/-- Remove every unsaturated site in A using a cutoff around its bad box.
The cost is uniform in the number of layers and in the two radii. -/
theorem exists_mask :
    ∃ K : ℝ, 0 < K ∧ ∀ r s : ℕ, 0 < r → r ≤ s →
      ∀ (a : Site) (F : Profile) (B A : Finset Site),
        let v := shift a (tent s)
        (∀ x, 0 ≤ F x ∧ F x ≤ v x) →
        (∀ x ∈ A, x ∈ v.support → F x ≠ v x → ∃ o ∈ B, x - o ∈ box r) →
        ∃ g : Profile, (v - F - g).support ⊆ v.support \ A ∧
          cost r g ≤ K * ((r : ℝ)^3 * B.card + (r : ℝ)^2 * gradientSq F) := by
  refine ⟨3125, by norm_num, ?_⟩
  intro r s hr hrs a F B A v hF hcover
  refine ⟨maskedResidual r B v F, support_sub_maskedResidual hr hF hcover, ?_⟩
  refine (cost_maskedResidual_le hr hrs hF B).trans ?_
  linarith only [mul_nonneg (sq_nonneg (r : ℝ)) (gradientSq_nonneg F)]

end IsingI
end
