module

public import StressTensor.Orbit.Graph
public import StressTensor.Orbit.Uniform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! The strict exponent margin converts the uniform row budget for a
slightly higher power into a uniform tail estimate. The offsets of all
orbit images are allowed to vary independently. -/

@[expose] public section
noncomputable section
namespace StressTensor.Orbit

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT.Sampling
open scoped Topology

theorem tail_of_power {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {Y : ℕ → X → ℝ} {B t : ℝ} (hY : ∀ n x, 0 ≤ Y n x)
    (hi : ∀ n, Integrable (Y n) ρ) (hb : ∀ n, (∫ x, Y n x ∂ρ) ≤ B)
    (ht : 0 < t) (ht' : t < 1) :
    Tail ρ (fun n x => Y n x ^ t) := by
  intro ε hε
  have ht₀ := tendsto_rpow_neg_atTop (sub_pos.mpr ht')
  have htB : Tendsto (fun A : ℝ => A ^ (-(1-t)) * B) atTop (𝓝 0) := by
    simpa only [zero_mul] using ht₀.mul_const B
  obtain ⟨A,hA,ha⟩ := ((eventually_gt_atTop 0).and (htB.eventually_le_const hε)).exists
  have hc : 0 ≤ A ^ (-(1-t)) := by positivity
  refine ⟨A ^ t, by positivity, Eventually.of_forall fun n =>
    ⟨fun x => A ^ (-(1-t)) * Y n x, (hi n).const_mul _, fun x => mul_nonneg hc (hY _ _), ?_, ?_⟩⟩
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hb n) hc).trans ha
  refine Eventually.of_forall fun x => ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (hY n x) _)]
  rcases le_total (Y n x) A with h|h
  · exact (Real.rpow_le_rpow (hY _ _) h ht.le).trans
      (le_add_of_nonneg_right (mul_nonneg hc (hY _ _)))
  refine le_trans ?_ (le_add_of_nonneg_left (Real.rpow_nonneg hA.le _))
  calc
    Y n x ^ t = Y n x ^ (-(1 - t)) * Y n x := by
      rw [← Real.rpow_add_one (hA.trans_le h).ne', show -(1-t)+1 = t by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos hA h (neg_nonpos.mpr (sub_nonneg.mpr ht'.le))) (hY _ _)

namespace Plan

variable {n m k : ℕ} {δ β β' : ℝ}

private theorem edge_power (p : Plan n m) (hδ : 0 < δ) (hb : 0 < β) (hb' : 0 < β')
    (R : ℝ) (i j : Fin m) (x : Config 2 n) :
    p.edge δ β R i j x = (p.edge δ β' R i j x) ^ (β / β') := by
  have hp : -β' * (β / β') = -β := by field_simp
  unfold edge
  split
  · rw [← Real.rpow_mul hδ.le, hp]
  unfold power Set.indicator
  split_ifs
  · rw [← Real.rpow_mul (norm_nonneg _), hp]
  exact (Real.zero_rpow (div_pos hb hb').ne').symm

theorem matching_tail (p : ℕ → Plan n m) (e : PairLabel k ≃ Fin m)
    (hδ : 0 < δ) (hb : 0 < β) (hb' : β < 3/2) (R L : ℝ) :
    Tail (configurationVolume L n) (fun j x =>
      ∏ l, (p j).edge δ β R (e (l,0)) (e (l,1)) x) := by
  obtain ⟨γ,hγ₁,hγ₂⟩ := exists_between hb'
  have hγ := hb.trans hγ₁
  let f j x l := (p j).edge δ γ R (e (l,0)) (e (l,1)) x
  have ht : Tail (configurationVolume L n) (fun j x => (∏ l, f j x l) ^ (β / γ)) := by
    refine tail_of_power (B := budget (localVolume L) (cost δ γ R L) n)
      (fun j x => Finset.prod_nonneg fun l _ => (p j).edge_nonneg hδ _ _ _ _ _)
      (fun j => (p j).integrable_matching e hδ hγ₂ R L) ?_ (div_pos hb hγ)
      ((div_lt_one hγ).mpr hγ₁)
    intro j
    simpa only [Fintype.card_fin] using
      ((p j).sections e hδ hγ₂ R L).bound _ ((p j).degree e)
  refine ht.mono (Eventually.of_forall fun j => Eventually.of_forall fun x => ?_)
  dsimp only [f]
  rw [← Real.finsetProd_rpow _ _ (fun l _ => (p j).edge_nonneg hδ _ _ _ _ _)]
  simp only [edge_power (p j) hδ hb hγ, le_refl]

theorem wick_tail (p : ℕ → Plan n (k*2)) (hδ : 0 < δ)
    (hb : 0 < β) (hb' : β < 3/2) (C R L : ℝ) :
    Tail (configurationVolume L n) (fun j x =>
      pairedSum k (fun i l => C * (p j).edge δ β R i l x)) := by
  unfold pairedSum
  apply Tail.const_mul
  apply Tail.sum
  intro π
  simp only [Finset.prod_mul_distrib, Fin.prod_const]
  exact (matching_tail p (π.trans finProdFinEquiv) hδ hb hb' R L).const_mul _

end Plan
end StressTensor.Orbit
end
