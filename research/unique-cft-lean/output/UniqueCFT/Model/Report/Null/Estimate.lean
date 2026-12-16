module

public import UniqueCFT.Model.Report.Null.SeriesBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The finite table recovers pairings of any rapidly localized magnetic
series with remote bounded field tests, to every inverse power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient boundedSeries sumSeries localSpace inside outside packetRadius)
open scoped Classical RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {i : P.menu.I} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A} {R Δ A B r : ℝ} {k : ℕ} {S : Finset Site}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)

theorem series_estimate (h : Fixed P i μ n hn Δ K) (hL : Local K R) (a : P.menu.A)
    (u : boundedSeries μ) (hB : 0 < B) (d : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ k : ℕ in atTop, ∀ G : Ambient μ,
      G ∈ localSpace μ (outside (8*(k:ℝ))) → (∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) →
      (1+(k:ℝ))^d * |⟪∑' j,u.val j,G⟫ -
        ⟪readField μ hL a (box (4*k)) (fun x => Projection.mean μ K (box (4*k)) x G),
          ∑' j,u.val j⟫| ≤ M := by
  obtain ⟨A,hA,ha⟩ := series_bound u
  obtain ⟨C,hC,hc⟩ := series_tail u d
  refine ⟨C*B+(A*B*3+C*B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 10,(defect_decay d).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk hq G hg hG
  let v := ∑' j,u.val j
  let z := ∑ j ∈ Finset.range (k/40), u.val j
  let q := (1+(k:ℝ))^d
  have hq' : 0 ≤ q := by unfold q; positivity
  let W := readField μ hL a (box (4*k)) (fun x => Projection.mean μ K (box (4*k)) x G)
  have hW : ‖W‖ ≤ B := readField_norm μ hL a _ (fun x => mean_bound hL _ x hG)
  have h₁ : q * |⟪v,G⟫ - ⟪z,G⟫| ≤ C*B := by
    rw [←inner_sub_left]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq').trans ?_
    rw [←mul_assoc]
    exact mul_le_mul (hc k) (ambient_bound hB.le hG) (norm_nonneg _) hC
  have h₂ : q * |⟪W,z⟫ - ⟪W,v⟫| ≤ C*B := by
    rw [abs_sub_comm,←inner_sub_right]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hq').trans ?_
    rw [mul_comm ‖W‖,←mul_assoc]
    exact mul_le_mul (hc k) hW (norm_nonneg _) hC
  have h₃ : q * |⟪z,G⟫ - ⟪W,z⟫| ≤ A*B*3 := by
    have hs : box (2*k) ⊆ box (4*k) := fun _ hi => mem_box_iff_latticeRadius_le.mpr
      ((mem_box_iff_latticeRadius_le.mp hi).trans (by omega))
    have hd := covariance_integral h hL a hk le_rfl hs z G
      (early_series u k) hg hA hB (ha _) hG
    refine (mul_le_mul_of_nonneg_left hd hq').trans ?_
    rw [←mul_assoc (A*B),mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (le_of_lt hq)
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ ⟪z,G⟫ _) hq').trans ?_
  rw [mul_add]
  refine add_le_add h₁ ((mul_le_mul_of_nonneg_left (abs_sub_le _ ⟪W,z⟫ _) hq').trans ?_)
  rw [mul_add]
  exact add_le_add h₃ h₂

end UniqueCFT.Report.Null
end
