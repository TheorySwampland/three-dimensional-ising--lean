module

public import StressTensor.Affine.Translation.Physical
public import StressTensor.Affine.Exchange.Mesh
import NonzeroQFT.AtlasUpperCubeGeometry

/-! The sum over all occupied centers includes the cells meeting the
boundary. The exact division by the number of offsets leaves a cubic
volume bound in physical width units. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open QFTModel.Ising3D
open UniqueCFT.Report.Response.Block (cell_subset owner_mem)
open UniqueCFT.Report.Seam (cell_radius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le box_card_cast)
open IsingI.Harnack (radius_triangle radius_symm)
open scoped BigOperators

variable {n s : ℕ} {M B : ℝ}

theorem row_location (hs : 0 < s) (hn : s ≤ n) (p : Row (box n) s) :
    rowSite (box n) s p ∈ box (n+s) := by
  obtain ⟨o,j⟩ := p
  have ho : o.val ∈ box n := mem_box_iff_latticeRadius_le.mpr
    ((mem_box_iff_latticeRadius_le.mp (cell_subset s o.property)).trans hn)
  obtain ⟨x,hx,he⟩ := (mem_centers hs ho).mp j.property
  have hu := owner_mem hs (x - o.val)
  rw [he] at hu
  have hd := cell_radius hu
  rw [sub_sub] at hd
  have ht := radius_triangle (o.val + s • j.val) x 0
  rw [sub_zero, sub_zero, radius_symm _ x] at ht
  apply mem_box_iff_latticeRadius_le.mpr
  change latticeRadius (o.val + s • j.val) ≤ n + s
  have hx' := mem_box_iff_latticeRadius_le.mp hx
  omega

theorem row_count (hs : 0 < s) (hn : s ≤ n) (hm : (n:ℝ)/s ≤ M) :
    (Fintype.card (Row (box n) s):ℝ) ≤ (5*M)^3 * (s:ℝ)^3 := by
  let f := fun p : Row (box n) s => (⟨rowSite _ _ p, row_location hs hn p⟩ : ↥(box (n+s)))
  have hf : Function.Injective f :=
    fun _ _ h => rowSite_injective (box n) hs (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective f hf
  rw [Fintype.card_coe] at h
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hn' : (s:ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  refine (Nat.cast_le.mpr h).trans ?_
  rw [show ((box (n+s)).card:ℝ) = (2*((n+s:ℕ):ℝ)+1)^3 from box_card_cast _, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith [(div_le_iff₀ hs').mp hm]

theorem offset_estimate (hs : 0 < s) (hn : s ≤ n) (hm : (n:ℝ)/s ≤ M)
    (F : ∀ o : Offset s, Label (box n) s o.val → ℝ) (hB : 0 ≤ B)
    (hf : ∀ o i, |F o i| ≤ B) :
    |𝔼 o : Offset s, ∑ i, F o i| ≤ (5*M)^3 * B := by
  let L := fun p : Row (box n) s => F p.1 p.2
  have he : ∑ o : Offset s, ∑ i, F o i = ∑ p, L p := by rw [Fintype.sum_sigma]
  rw [Fintype.expect_eq_sum_div_card, he, Exchange.offset_card, Nat.cast_pow, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)^3), div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun p _ => hf p.1 p.2)).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (row_count hs hn hm) hB).trans_eq (by ring)

end StressTensor.Affine.Translation
end

