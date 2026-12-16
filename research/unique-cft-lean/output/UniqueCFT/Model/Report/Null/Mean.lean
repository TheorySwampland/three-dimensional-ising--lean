module

public import UniqueCFT.Model.Report.Null.Box
public import UniqueCFT.Lattice.Report.Null.Cut
public import UniqueCFT.Lattice.Report.Lift.Pair
public import UniqueCFT.Model.Report.Projection.Sphere
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Conditioning the truncated reading on any finite exterior table
factors through the separating sphere. The normalization by the
record mass preserves the essential bound of the sphere projection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Lift _root_.UniqueCFT.Radial
open scoped Classical RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {A : Type} [Fintype A] {K : Kernel A} {R B Δ : ℝ} {k : ℕ} {O : Finset Site}
    {u : Ambient μ} {f : ℕ → (Site → A) → ℝ}

theorem mean_bound (hL : Local K R) (O : Finset Site) (x : Site → A)
    (h : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) : |Projection.mean μ K O x u| ≤ B := by
  have hm := Projection.mass_pos hL μ O x
  rw [Projection.mean,abs_div,abs_of_pos hm,div_le_iff₀ hm,←Real.norm_eq_abs,
    Projection.mass,←integral_const_mul]
  refine norm_integral_le_of_norm_le (((Projection.bounded_record hL μ O x).integrable
    le_rfl).const_mul _) ?_
  filter_upwards [h] with X hX
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Projection.positive K O x X)]
  exact mul_le_mul_of_nonneg_right hX (Projection.positive K O x X).le

theorem mean_shell (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (hL : Local K R) (hr : R < 1/2) (hk : 0 < k) (ho : Disjoint O (box k))
    (x : Site → A) (hu : u ∈ localSpace μ (insideAt 0 ((k:ℝ)/2))) :
    Projection.mean μ K O x u = Projection.mean μ K O x
      ((sphereAt μ 0 ((k:ℝ)/2)).starProjection u) := by
  let v := (sphereAt μ 0 ((k:ℝ)/2)).starProjection u
  have hv : v ∈ localSpace μ (insideAt 0 ((k:ℝ)/2)) :=
    ((sphereAt μ 0 ((k:ℝ)/2)).starProjection_apply_mem u).1
  have hu' := (localSpace μ _).sub_mem hu hv
  have he : Projection.mean μ K O x (u-v) = 0 := by
    unfold Projection.mean
    rw [sphere_test hμ hcf 0 (half_pos (Nat.cast_pos.mpr hk)) hu _
      (Projection.recorded hL x (fun _ hi =>
        report_outside hr hk (Finset.disjoint_left.mp ho hi)))
      (fun X => (abs_of_pos (Projection.positive K O x X)).trans_le
        (Projection.record_le K O x X)),zero_div]
  rw [Projection.mean_eq hL _ _ hu',inner_sub_right,sub_eq_zero] at he
  rw [Projection.mean_eq hL _ _ hu,Projection.mean_eq hL _ _ hv]
  exact he

theorem early_local (μ : FieldLaw) (hL : Local K R) (hr : R < 1/2)
    (a : A) (f : ℕ → (Site → A) → ℝ) {j k : ℕ} (hj : j ∈ Finset.range (k/40)) :
    readField μ hL a (box j) (f j) ∈ localSpace μ (insideAt 0 ((k:ℝ)/2)) := by
  have hh : (j+1)*40 ≤ k := by rw [Finset.mem_range] at hj; omega
  have he : ((j:ℝ)+1)*40 ≤ (k:ℝ) := by exact_mod_cast hh
  rw [insideAt_zero]
  refine localSpace_mono μ ?_ (readField_box μ hL hr a j (f j))
  intro z hz
  exact (show radius z < 10*((j:ℝ)+1) from hz).trans_le
    (by linarith only [he,Nat.cast_nonneg (α := ℝ) k] : 10*((j:ℝ)+1) ≤ (k:ℝ)/2)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem truncation_mean (μ : FieldLaw) (hL : Local K R) (hr : R < 1/2)
    (a : A) (hf : ∀ j, Reads (box j) (f j)) (ho : Disjoint O (box k)) (x : Site → A) :
    fixedMean (table μ hL) O x (truncation f k) =
      Projection.mean μ K O x (∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j)) := by
  let _ : Nonempty A := ⟨a⟩
  have hi (j) : Integrable (f j) (table μ hL) := by
    let _ : TopologicalSpace A := ⊥
    let _ : DiscreteTopology A := ⟨rfl⟩
    exact integrable_reading _ (hf j).continuous
  have hv (j : ℕ) (h : j ∈ Finset.range (k/40)) := early_local μ hL hr a f h
  have hsum : (∑ j ∈ Finset.range (k/40), readField μ hL a (box j) (f j)) ∈
      localSpace μ (insideAt 0 ((k:ℝ)/2)) := Submodule.sum_mem _ hv
  rw [Projection.mean_eq hL _ _ hsum,inner_sum,fixedMean]
  unfold truncation
  rw [integral_finsetSum _ (fun j _ => (hi j).integrableOn),Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Projection.mean_eq hL _ _ (hv j hj),Lift.table_pair μ hL a
    (ho.mono_right (box_included hj)) _ (hf j),Lift.table_record]
  rfl

end UniqueCFT.Report.Null
end
