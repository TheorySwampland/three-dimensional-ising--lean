module

public import UniqueCFT.Lattice.Report.Arc.Posterior
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Products of normalized readings have polynomial growth in
the number of observations. Each factor contributes one more
power of the augmentation ideal to the difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Posterior

open QFTModel.Ising3D Null
open scoped Classical

variable {A I : Type} [CommRing A] [Algebra ℝ A] [Fintype I] (B : Null.Base A)
    (K : I → A) (hK : ∀ i, B.residue (K i) = 1)

include hK in
private theorem bounded_layer (d : ℕ) (l : A →ₗ[ℝ] ℝ) (hl : ∀ t ∈ B.ideal^d, l t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset Site) (g : Site → I),
      |l (∏ t ∈ s, K (g t))| ≤ C*(1+(s.card:ℝ))^d := by
  induction d generalizing l with
  | zero =>
    refine ⟨0,le_rfl,fun s g => ?_⟩
    rw [hl _ (by rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top),abs_zero,zero_mul]
  | succ d ih =>
    let L (i : I) := l.comp (LinearMap.mulLeft ℝ (K i-1))
    have hn (i : I) (t : A) (ht : t ∈ B.ideal^d) : L i t = 0 := by
      have hi : K i-1 ∈ B.ideal := show B.residue (K i-1) = 0 by
        rw [map_sub,hK,map_one,sub_self]
      apply hl
      rw [pow_succ']
      exact Ideal.mul_mem_mul hi ht
    choose D hD h using fun i => ih (L i) (hn i)
    let C := |l 1| + ∑ i, D i
    have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => hD _)
    have hDC (i : I) : D i ≤ C :=
      (Finset.single_le_sum (f := D) (fun _ _ => hD _) (Finset.mem_univ i)).trans
        (le_add_of_nonneg_left (abs_nonneg _))
    refine ⟨C,hC,fun s g => ?_⟩
    induction s using Finset.induction_on with
    | empty =>
      simpa only [Finset.prod_empty,Finset.card_empty,Nat.cast_zero,add_zero,one_pow,mul_one]
        using (show |l 1| ≤ C from le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hD _))
    | @insert t s ht hs =>
      let v := ∏ b ∈ s, K (g b)
      have he : l (K (g t) * v) = l v + L (g t) v := by
        change _ = l v + l ((K (g t) - 1)*v)
        rw [sub_mul,one_mul,map_sub,add_sub_cancel]
      rw [Finset.prod_insert ht,Finset.card_insert_of_notMem ht,Nat.cast_add,Nat.cast_one,he]
      apply (abs_add_le _ _).trans
      apply (add_le_add hs ((h (g t) s g).trans (mul_le_mul_of_nonneg_right
        (hDC (g t)) (by positivity)))).trans
      let x := 1+(s.card:ℝ)
      change C*x^(d+1) + C*x^d ≤ C*(1+((s.card:ℝ)+1))^(d+1)
      rw [show 1+((s.card:ℝ)+1) = x+1 by unfold x; ring,pow_succ,pow_succ]
      have hx : 0 ≤ x := by unfold x; positivity
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hx (le_add_of_nonneg_right zero_le_one) d) (by positivity)) hC)
      exact le_of_eq (by ring)

include hK in
theorem bounded_product (l : A →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : Finset Site) (g : Site → I),
      |l (∏ t ∈ s, K (g t))| ≤ C*(1+(s.card:ℝ))^B.order := by
  refine bounded_layer B K hK B.order l fun t ht => ?_
  rw [Base.ideal,B.nil,Submodule.mem_bot] at ht
  rw [ht,map_zero]

end UniqueCFT.Report.Arc.Posterior
end
