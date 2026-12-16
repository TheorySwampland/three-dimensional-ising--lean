module

public import IsingI.Magnetic.Thermodynamic
import IsingI.Barrier.Tangent
import IsingI.Barrier.Response
import NonzeroQFT.AtlasUpperCubeGeometry
import NonGaussianQFT.Grid.Limit

/-!
# Nondegeneracy at the reference field

At fixed source support, the pressure is bounded above by the total
field times the homogeneous response. The lower bound from the zero-field
second moment survives free exhaustion. Using a doubled cube as the
source gives a universal lower bound at the susceptibility scale.
-/

@[expose] public section
noncomputable section
namespace IsingI.Magnetic

open ConstructiveQFT.Model.Ising3D.ScalingLimit Filter
open scoped Topology

private theorem sum_source {S D : Finset Site} (hSD : S ⊆ D) (h : ℝ) (F : Site → ℝ) :
    (∑ i : ↥D, (if i.val ∈ S then h else 0) * F i.val) = h * ∑ x ∈ S, F x := by
  simp only [ite_mul, zero_mul, ← Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_bij (fun i _ => i.val)
  · exact fun _ hi => (Finset.mem_filter.mp hi).2
  · exact fun _ _ _ _ he => Subtype.ext he
  · exact fun x hx => ⟨⟨x, hSD hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  · exact fun _ _ => rfl

private theorem finite_source {S D : Finset Site} (hSD : S ⊆ D) {h : ℝ} (hh : 0 ≤ h) :
    1 + h ^ 2 * (∑ x ∈ S, ∑ y ∈ S, Grid.G D x y) / 2 ≤
      Real.exp (S.card * h * homogeneous h) := by
  let H (i : ↥D) := if i.val ∈ S then h else 0
  have hH : 0 ≤ H := fun _ => ite_nonneg hh le_rfl
  have hH' : H ≤ fun _ => h := by intro i; unfold H; split <;> first | exact hh | exact le_rfl
  have he : Barrier.pair (Wall.J D) H H = h ^ 2 * (∑ x ∈ S, ∑ y ∈ S, Grid.G D x y) := by
    calc
      _ = ∑ i : ↥D, H i * ∑ j : ↥D, H j * Grid.G D i.val j.val := by
        simp only [Barrier.pair, Wall.correlation_eq, Finset.mul_sum, mul_assoc]
      _ = ∑ i : ↥D, H i * (h * ∑ y ∈ S, Grid.G D i.val y) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show (∑ j : ↥D, H j * Grid.G D i.val j.val) = _ from
          sum_source hSD h (Grid.G D i.val)]
      _ = h * ∑ x ∈ S, h * ∑ y ∈ S, Grid.G D x y :=
        sum_source hSD h (fun x => h * ∑ y ∈ S, Grid.G D x y)
      _ = _ := by rw [← Finset.mul_sum, sq, mul_assoc]
  rw [← he]
  apply (Barrier.one_add_half_pair_le_exp_P _ _).trans
  apply Real.exp_le_exp.mpr
  have ht := Barrier.tangent (Wall.J D) H 0
  simp only [Barrier.P_zero, Pi.zero_apply, zero_sub, neg_mul, Finset.sum_neg_distrib] at ht
  calc
    _ ≤ ∑ i, H i * DSS.mean (Wall.J D) H i := by linarith only [ht]
    _ ≤ ∑ i, H i * homogeneous h := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left ((DSS.mean_mono _ (Wall.J_nonneg D) _ _ hH' i).trans
        (finite_le_homogeneous hh D i)) (hH i)
    _ = h * ∑ _x ∈ S, homogeneous h := sum_source hSD h (fun _ => homogeneous h)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A second-moment lower bound for the homogeneous-field magnetization
from any finite window. -/
theorem source_lower (ν : CriticalState) (S : Finset Site) {h : ℝ} (hh : 0 ≤ h) :
    1 + h ^ 2 * (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x)) / 2 ≤
      Real.exp (S.card * h * homogeneous h) := by
  have ht : Tendsto (fun n : ℕ => ∑ x ∈ S, ∑ y ∈ S, Grid.G (box n) x y) atTop
      (𝓝 (∑ x ∈ S, ∑ y ∈ S, spinCorrelation ν (y - x))) :=
    tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => Grid.tendsto_G_box ν x y
  exact le_of_tendsto (((ht.const_mul (h ^ 2)).div_const 2).const_add 1)
    ((eventually_subset_box S).mono fun n hn => finite_source hn hh)

theorem homogeneous_nonneg {h : ℝ} (hh : 0 ≤ h) : 0 ≤ homogeneous h :=
  le_trans (DSS.mean_nonneg _ (Wall.J_nonneg _) _ (fun _ => hh) _)
    (le_ciSup (center_bddAbove h) 0)

/-- The response at the reference field is bounded away from zero in
susceptibility units, uniformly over integer radii. -/
theorem homogeneous_lower (ν : CriticalState) {R : ℕ} (hR : 0 < R) :
    Real.log (3 / 2) / 125 * amplitude ν R ≤ homogeneous (baseField ν R) := by
  have hχ := ν.boxSusceptibility_pos R
  have hb := baseField_pos ν hR
  have ha := amplitude_pos ν hR
  have h₁ : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hc : (R : ℝ) ^ 3 ≤ ((box R).card : ℝ) := by
    rw [box_card_cast]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hc' : ((box (2 * R)).card : ℝ) ≤ 125 * (R : ℝ) ^ 3 := by
    rw [box_card_cast]
    push_cast
    calc
      _ ≤ (5 * (R : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by ring
  have he : baseField ν R ^ 2 * ((R : ℝ) ^ 3 * boxSusceptibility ν R) = 1 := by
    rw [baseField, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hsum : 1 ≤ baseField ν R ^ 2 *
      (∑ x ∈ box (2 * R), ∑ y ∈ box (2 * R), spinCorrelation ν (y - x)) := by
    conv_lhs => rw [← he]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hc hχ.le).trans
      (box_card_mul_sum_le_sum_pair_displacement R _ ν.spinCorrelation_nonneg)) (sq_nonneg _)
  have hl : Real.log (3 / 2) ≤ ((box (2 * R)).card : ℝ) * baseField ν R *
      homogeneous (baseField ν R) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    exact le_trans (by linarith only [hsum]) (source_lower ν (box (2 * R)) hb.le)
  have hm := homogeneous_nonneg hb.le
  have hu := hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hb.le) hm)
  rw [← baseField_mul_susceptibility ν hR, div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (mul_pos hb hχ).le
    _ = homogeneous (baseField ν R) * 125 *
        (baseField ν R ^ 2 * ((R : ℝ) ^ 3 * boxSusceptibility ν R)) := by ring
    _ = _ := by rw [he, mul_one]

end IsingI.Magnetic
end
