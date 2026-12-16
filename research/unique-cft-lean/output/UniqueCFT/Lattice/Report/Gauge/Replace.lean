module

public import UniqueCFT.Lattice.Report.Gauge.Record
import Mathlib.Tactic.Ring

/-! A telescoping comparison over the changed letters. The covariance
bound is uniform over mixed histories, while only the changed cells
contribute to the sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Gauge

open QFTModel.Ising3D MeasureTheory Mixing Filter Seam
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {D n k j s : ℕ} {z i : Site} {I J T S U : Finset Site}
    {F G X Y : Reading} {r C ρ ε δ m t : ℝ}

variable {K L : Tags P D} {x : Site → P.menu.A} {a : Site → ℝ}

theorem telescope (x : Site → P.menu.A) (X F : Reading)
    (hs : S ⊆ I) (he : ∀ z ∈ I, z ∉ S → K z = L z)
    (h : ∀ z ∈ S, ∀ H : Tags P D,
      |weightedMean ν (fun σ => X σ * record H x (I.erase z) σ * atom (K z) z (x z) σ) F -
        weightedMean ν (fun σ => X σ * record H x (I.erase z) σ * atom (L z) z (x z) σ) F| ≤
        a z) :
    |weightedMean ν (fun σ => X σ * record K x I σ) F -
      weightedMean ν (fun σ => X σ * record L x I σ) F| ≤ ∑ z ∈ S, a z := by
  induction S using Finset.induction_on generalizing K with
  | empty =>
    rw [record_congr (K := K) (L := L) x (I := I) (fun z hz => he z hz (by simp)),
      sub_self,abs_zero,Finset.sum_empty]
  | @insert z S hz ih =>
    let H := Function.update K z (L z)
    have h₀ := hs (Finset.mem_insert_self z S)
    have h₁ (i) (hi : i ∈ S) : H i = K i :=
      Function.update_of_ne (by rintro rfl; exact hz hi) _ _
    have h₂ : record K x (I.erase z) = record H x (I.erase z) :=
      record_congr x fun _ hi => (Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _).symm
    rw [Finset.sum_insert hz]
    apply (abs_sub_le _ (weightedMean ν (fun σ => X σ * record H x I σ) F) _).trans
    apply add_le_add
    · have hu := h z (Finset.mem_insert_self z S) K
      have hk (σ) : X σ * record K x (I.erase z) σ * atom (K z) z (x z) σ =
          X σ * record K x I σ := by rw [mul_assoc, record_erase K x h₀]
      have hl (σ) : X σ * record K x (I.erase z) σ * atom (L z) z (x z) σ =
          X σ * record H x I σ := by
        rw [mul_assoc,h₂,← record_erase H x h₀,show H z = L z from Function.update_self _ _ _]
      simpa only [hk,hl] using hu
    · refine ih (K := H) (fun i hi => hs (Finset.mem_insert_of_mem hi)) ?_ ?_
      · intro i hi ht
        by_cases e : i = z
        · subst i
          exact Function.update_self _ _ _
        exact (Function.update_of_ne e _ _).trans (he i hi (by simp [e,ht]))
      intro i hi B
      rw [h₁ i hi]
      exact h i (Finset.mem_insert_of_mem hi) B

def expense (C m : ℝ) := 2 * C / m^2

theorem expense_nonneg (hc : 0 ≤ C) (m : ℝ) : 0 ≤ expense C m :=
  div_nonneg (mul_nonneg (by norm_num) hc) (sq_nonneg _)

theorem compare_records (h : Forecast ν D r C) (hr : P.R ≤ r) (hc : 0 ≤ C)
    (hm : 0 < m) (hm' : m ≤ P.menu.floor / 2)
    (hx : Positive T X) (hf : SpinLocal U F) (x : Site → P.menu.A)
    (hs : S ⊆ I) (he : ∀ z ∈ I, z ∉ S → K z = L z)
    (hd : Disjoint T (region D S)) (hd' : Disjoint U (region D S))
    (hl : ∀ z ∈ S, Restart.LetterClose (K z) (L z) δ)
    (ha : ∀ z ∈ S, 0 ≤ a z)
    (hb : ∀ z ∈ S, ∀ H : Tags P D,
      Contrast ν (fun σ => X σ * record H x (I.erase z) σ) F (cell D z) (a z)) :
    |weightedMean ν (fun σ => X σ * record K x I σ) F -
      weightedMean ν (fun σ => X σ * record L x I σ) F| ≤
        expense C m * δ * ∑ z ∈ S, a z := by
  rw [Finset.mul_sum]
  refine telescope x X F hs he ?_
  intro z hz H
  refine (h.exchange hc hm (hx.product (record_positive H x (I.erase z))) hf
    (Finset.disjoint_union_left.mpr ⟨hd.mono_right (region_cell D hz),
      region_away D (Finset.notMem_erase _ _)⟩) (hd'.mono_right (region_cell D hz))
    (atom_positive (K z) z (x z)) (atom_positive (L z) z (x z))
    (fun σ => hm'.trans (atom_lower _ _ _ σ)) (fun σ => hm'.trans (atom_lower _ _ _ σ))
    (atom_upper _ _ _) ?_ (hb z hz H)).trans ?_
  · intro σ τ e
    exact congrArg₂ (· - ·) (atom_inner (K z) hr z (x z) σ τ e)
      (atom_inner (L z) hr z (x z) σ τ e)
  · have ht : (∫ σ, |atom (K z) z (x z) σ - atom (L z) z (x z) σ| ∂ν.val.toMeasure) ≤ δ :=
      hl z hz z (x z)
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht hc) (ha z hz))
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg m)).trans_eq ?_
    unfold expense
    ring

end UniqueCFT.Report.Gauge
end
