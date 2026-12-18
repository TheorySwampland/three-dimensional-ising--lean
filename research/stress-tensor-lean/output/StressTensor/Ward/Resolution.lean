module

public import StressTensor.Ward.Error
public import StressTensor.Affine.Translation.Power
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Block projection of a smooth magnetic leg in the presence of an
arbitrary reveal mask. Blocks that straddle the mask have no admissible
representative and receive coefficient zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (box_card_cast latticeRadius)
open StressTensor.Affine.Translation (Resolution exponent)

variable {ν : CriticalState} {κ : Type} {n s : ℕ} {B : ℝ}
  {S bad : Finset ↥(box n)} {π : ↥(box n) → κ}

private theorem count_box (hn : 0 < n) : ((box n).card:ℝ) ≤ 27 * (n:ℝ)^3 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [show ((box n).card:ℝ) = (2*(n:ℝ)+1)^3 from box_card_cast n]
  exact (pow_le_pow_left₀ (by positivity) (show 2*(n:ℝ)+1 ≤ 3*n by linarith) 3).trans_eq (by ring)

theorem budget_box (hn : 0 < n) {v : Site → ℝ} (hv : ∀ x ∈ box n, |v x| ≤ B) :
    Budget n (box n) v (6*B) := by
  have h := Finset.sum_le_sum (s := box n) fun x hx =>
    sq_le_sq.mpr ((hv x hx).trans (le_abs_self B))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  refine h.trans ((mul_le_mul_of_nonneg_right (count_box hn) (sq_nonneg _)).trans ?_)
  nlinarith [mul_nonneg (sq_nonneg B) (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3)]

private theorem budget_exceptional (hs : 0 < s) (hn : s ≤ n)
    (hc : (bad.card:ℝ) ≤ (s:ℝ)^(-exponent)*(24*((n:ℝ)/s))^3*(s:ℝ)^3)
    {v : Site → ℝ} (hv : ∀ i : ↥(box n), |v i.val| ≤ 2*B)
    (he : ∀ i : ↥(box n), i ∉ bad → |v i.val| ≤ 2*(s:ℝ)^(-exponent)*B) :
    Budget n (box n) v ((100*(s:ℝ)^(-exponent/2))*(6*B)) := by
  let δ := (s:ℝ)^(-exponent)
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hp := zero_lt_one.trans_le hs'
  have hδ : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs'
    (neg_nonpos.mpr Affine.Translation.exponent_pos.le)
  have hb : (bad.card:ℝ) ≤ 24^3 * δ * (n:ℝ)^3 := hc.trans_eq (by
    unfold δ
    field_simp)
  have h (i : ↥(box n)) : (v i.val)^2 ≤ (2*δ*B)^2 + if i ∈ bad then (2*B)^2 else 0 := by
    by_cases hi : i ∈ bad
    · rw [ite_eq_left hi]
      exact (sq_le_sq.mpr ((hv i).trans (le_abs_self _))).trans (le_add_of_nonneg_left (sq_nonneg _))
    rw [ite_eq_right hi, add_zero]
    exact sq_le_sq.mpr ((he i hi).trans (le_abs_self _))
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    nsmul_eq_mul, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul] at hsum
  unfold Budget
  rw [← Finset.sum_coe_sort (box n)]
  refine hsum.trans ((add_le_add
    (mul_le_mul_of_nonneg_right (count_box (hs.trans_le hn)) (sq_nonneg _))
    (mul_le_mul_of_nonneg_right hb (sq_nonneg _))).trans ?_)
  have heq : ((s:ℝ)^(-exponent/2))^2 = δ := by
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num [δ]
  rw [mul_pow (100 * _), mul_pow (100:ℝ), heq]
  have hh := mul_le_mul_of_nonneg_right (show δ^2 ≤ δ by nlinarith)
    (mul_nonneg (sq_nonneg B) (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3))
  nlinarith [mul_nonneg hδ.le (mul_nonneg (sq_nonneg B)
    (pow_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) 3))]

theorem resolution_budget (hs : 0 < s) (hn : s ≤ n)
    (h : Resolution s (24*((n:ℝ)/s)) (Affine.strength ν s) S π bad)
    (hB : 0 < B) (v : Site → ℝ) (hv : ∀ x ∈ box n, |v x| ≤ B)
    (hl : ∀ x ∈ box n, ∀ y ∈ box n, |v x - v y| ≤ B * (latticeRadius (x-y):ℝ) / s) :
    ∃ w : Site → ℝ, Budget n (box n) v (6*B) ∧ Budget n (box n) w (6*B) ∧
      Budget n (box n) (v-w) ((100*(s:ℝ)^(-exponent/2))*(6*B)) ∧
      ∀ i j : ↥(box n), π i = π j →
        (if i ∈ S then w i.val else 0) = (if j ∈ S then w j.val else 0) := by
  classical
  let Keeps (k : κ) := ∃ i : ↥(box n), π i = k ∧ i ∉ bad
  let F (k : κ) := if hk : Keeps k then v hk.choose.val else 0
  let w (x : Site) := if hx : x ∈ box n then F (π ⟨x,hx⟩) else 0
  have hw (i : ↥(box n)) : w i.val = F (π i) := dite_eq_left i.property
  have hw' (x : Site) (hx : x ∈ box n) : |w x| ≤ B := by
    rw [show w x = F (π ⟨x,hx⟩) from hw ⟨x,hx⟩]
    unfold F
    split
    · exact hv _ (Subtype.property _)
    simpa only [abs_zero] using hB.le
  refine ⟨w, budget_box (hs.trans_le hn) hv, budget_box (hs.trans_le hn) hw',
    budget_exceptional hs hn h.card ?_ ?_, ?_⟩
  · intro i
    rw [Pi.sub_apply, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hv _ i.property) (hw' _ i.property))
  · intro i hi
    have hk : Keeps (π i) := ⟨i,rfl,hi⟩
    rw [Pi.sub_apply,hw,show F (π i) = v hk.choose.val from dite_eq_left hk]
    refine (hl _ i.property _ hk.choose.property).trans ?_
    have hd := h.diameter i hk.choose hk.choose_spec.1.symm
    have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
    rw [div_le_iff₀ hs']
    exact (mul_le_mul_of_nonneg_left hd hB.le).trans_eq (by ring)
  intro i j he
  rw [hw,hw,he]
  by_cases hk : Keeps (π j)
  · obtain ⟨k,hk',ho⟩ := hk
    have hm := (h.mask k i (hk'.trans he.symm) ho).symm.trans (h.mask k j hk' ho)
    rw [Affine.Amplified.mask_apply,Affine.Amplified.mask_apply] at hm
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp only [hi,hj,ite_true,ite_false] at hm ⊢
    · exact False.elim ((Affine.strength_pos ν s hs _).ne' hm)
    exact False.elim ((Affine.strength_pos ν s hs _).ne' hm.symm)
  simp only [F,dite_eq_right hk,ite_self]

end StressTensor.Ward
end
