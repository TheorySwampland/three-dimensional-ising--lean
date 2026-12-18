module

public import StressTensor.Orbit.Basic
import UniqueCFT.Lattice.Even.WickLimit

/-! Two replica bound for orbit products under the original Ising law.
Factor each Wick edge across its two ends. Four ends belong to each
pair of centers (xᵢ,yᵢ), so the only singular weight left at i is the
square of a two-point majorant. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open MeasureTheory Filter UniqueCFT UniqueCFT.Sampling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTInfra.Foundation StressTensor.Separation

variable {k : ℕ} {a β C δ R : ℝ} {ν : CriticalState} {p : NormalizationTest}
    {x y : Config 2 k} {b : Branch k} {W : Config 2 k → ℝ}

abbrev Double (k : ℕ) := PairLabel k × Fin 2

def copy (x y : Config 2 k) (c : Fin 2) : Config 2 k := if c = 0 then x else y

def weight (δ β : ℝ) (x y : Config 2 k) (i : Fin k) : ℝ :=
  δ ^ (-β) + ‖y i - x i‖ ^ (-β)

theorem weight_nonneg (hδ : 0 < δ) (x y : Config 2 k) (i : Fin k) :
    0 ≤ weight δ β x y i := by unfold weight; positivity

private def sampleBoth (P : Grid a) (b : Branch k) (x y : Config 2 k) (i : Double k) : Site :=
  sites b P (copy x y i.2) i.1

private theorem moment_both (ν : CriticalState) (p : NormalizationTest)
    (P : Grid a) (b : Branch k) (x y : Config 2 k) :
    (∫ σ, density ν p P b x σ * density ν p P b y σ ∂ν.val.toMeasure) =
      indexedDensity ν p a (sampleBoth P b x y) := by
  unfold indexedDensity density spinProduct
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  conv_rhs => rw [Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, sampleBoth, copy, ite_true, one_ne_zero, ite_false,
    Finset.prod_mul_distrib]

private theorem copy_mem {s : Config 2 k → Prop} (hx : s x) (hy : s y) (c : Fin 2) :
    s (copy x y c) := by unfold copy; split <;> assumption

private theorem weight_gap (hb : Gap W b δ) (hδ : 0 < δ) (hβ : 0 ≤ β)
    (hx : W x ≠ 0) (hy : W y ≠ 0) (hne : ∀ i, x i ≠ y i)
    (i j : Double k) (hij : i ≠ j) :
    let u := position b (copy x y i.2) i.1
    let v := position b (copy x y j.2) j.1
    u ≠ v ∧ ‖v-u‖ ^ (-β) ≤
      Real.sqrt (weight δ β x y i.1.1) * Real.sqrt (weight δ β x y j.1.1) := by
  intro u v
  by_cases h : i.1 = j.1
  · rcases i with ⟨i,c⟩
    rcases j with ⟨j,d⟩
    change i = j at h
    subst j
    have hd : ‖v-u‖ = ‖y i.1 - x i.1‖ := by
      change ‖act (b i) _ - act (b i) _‖ = _
      rw [act_distance]
      fin_cases c <;> fin_cases d <;> simp_all [copy, norm_sub_rev]
    refine ⟨(norm_sub_pos_iff.mp (hd.trans_gt (norm_sub_pos_iff.mpr (hne i.1).symm))).symm, ?_⟩
    rw [hd, Real.mul_self_sqrt (weight_nonneg hδ _ _ _)]
    exact le_add_of_nonneg_left (by positivity)
  have hs : δ ≤ ‖v-u‖ := hb _ _ (copy_mem (s := fun z => W z ≠ 0) hx hy i.2)
    (copy_mem (s := fun z => W z ≠ 0) hx hy j.2) i.1 j.1 h
  refine ⟨(norm_sub_pos_iff.mp (hδ.trans_le hs)).symm,
    (Real.rpow_le_rpow_of_nonpos hδ hs (neg_nonpos.mpr hβ)).trans ?_⟩
  have h' (l : Fin k) : δ ^ (-β) ≤ weight δ β x y l :=
    le_add_of_nonneg_right (by positivity)
  calc
    δ ^ (-β) = Real.sqrt (δ ^ (-β)) * Real.sqrt (δ ^ (-β)) :=
      (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (h' _)) (Real.sqrt_le_sqrt (h' _))
      (by positivity) (by positivity)

private theorem product_weight (hδ : 0 < δ) (x y : Config 2 k) :
    (∏ i : Double k, Real.sqrt (weight δ β x y i.1.1)) =
      ∏ l, weight δ β x y l ^ 2 := by
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two, Real.mul_self_sqrt (weight_nonneg hδ _ _ _), sq]

/-- Direct Wick bound at fixed mesh, allowing microscopic coincidences.
No relative density estimate or auxiliary probability law is needed. -/
theorem double_bound (hβ : 0 ≤ β) (hC : 0 ≤ C) (P : Grid a)
    (hp : ∀ (P Q : Grid a) (u v : Point 2), u ≠ v → ‖v - u‖ ≤ 2 * R →
       pair ν p P Q u v ≤ C * ‖v-u‖ ^ (-β))
    (hb : Gap W b δ) (hδ : 0 < δ)
    (hx : W x ≠ 0) (hy : W y ≠ 0) (hne : ∀ i, x i ≠ y i)
    (hrx : ∀ i, ‖x i‖ ≤ R) (hry : ∀ i, ‖y i‖ ≤ R) :
    |∫ σ, density ν p P b x σ * density ν p P b y σ ∂ν.val.toMeasure| ≤
      wickFactor (k*2) C * ∏ l, weight δ β x y l ^ 2 := by
  rw [moment_both, ← product_weight hδ]
  let e : PairLabel (k * 2) ≃ Double k :=
    Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _)
  refine factored_wick ν p a e _ (fun i => Real.sqrt (weight δ β x y i.1.1)) ?_
  intro i j hij
  have hr (l : Double k) : ‖position b (copy x y l.2) l.1‖ ≤ R := by
    rw [position, act_norm]
    exact copy_mem (s := fun z => ∀ d, ‖z d‖ ≤ R) hrx hry l.2 _
  obtain ⟨hn, hw⟩ := weight_gap hb hδ hβ hx hy hne i j hij
  have H := hp (reflectedGrid P (b i.1)) (reflectedGrid P (b j.1)) _ _ hn
    ((norm_sub_le _ _).trans (by linarith [hr i, hr j]))
  simpa only [pair, position, reflectedGrid_act, sampleBoth, sites] using
    H.trans (mul_le_mul_of_nonneg_left hw hC)

end StressTensor.Orbit
end
