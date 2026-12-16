module

public import UniqueCFT.Model.Report.Null.MarkExpectation
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Averaging one posterior returns the field average. Before
averaging, the conditional covariance estimate still holds at each
entire table for a product of two bounded local readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Mark

open Coupling MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Report Report.Lift Report.Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {m : ℕ → ℝ} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {R Δ A B : ℝ} {n : ℕ} {hn : 0 < n}
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {K : Kernel P.menu.A}
    (h : Fixed P i μ n hn Δ K) (hL : Local K R)
    {V W : Set (Point 2)} {u G H : Ambient μ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)

include h

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem posterior_limit (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V)
    (x : Site → P.menu.A) :
    Tendsto (fun j => mean μ K (box j) x u) atTop (𝓝 (posterior μ K u x)) := by
  obtain ⟨_,h'⟩ := physical_uniform h V hv
  exact h'.limit hu x

theorem posterior_measurable (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V) :
    Measurable (posterior μ K u) := by
  have : Nonempty P.menu.A := (K 0).nonempty
  exact measurable_of_tendsto_metrizable (fun j => (Null.reads_mean μ K (box j) u).measurable)
    (tendsto_pi_nhds.mpr (posterior_limit h hv hu))

include hL

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem posterior_bound_of (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V)
    (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) (x : Site → P.menu.A) :
    |posterior μ K u x| ≤ B :=
  le_of_tendsto (posterior_limit h hv hu x).abs
    (.of_forall fun _ => Projection.mean_bound hL hb _ x)

theorem posterior_integrable (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V)
    (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    Integrable (posterior μ K u) (table μ hL) :=
  Integrable.of_bound (posterior_measurable h hv hu).aestronglyMeasurable B
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact posterior_bound_of h hL hv hu hb x)

theorem posterior_expectation (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V)
    (hb : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ B) :
    (∫ x, posterior μ K u x ∂table μ hL) = ∫ X, u X ∂μ.toMeasure := by
  have : Nonempty P.menu.A := (K 0).nonempty
  let a := (K 0).nonempty.some
  have ht : Tendsto (fun j : ℕ => ∫ x, mean μ K (box j) x u ∂table μ hL)
      atTop (𝓝 (∫ x, posterior μ K u x ∂table μ hL)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (Null.reads_mean μ K (box j) u).measurable.aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall fun x => ?_)
      (.of_forall (posterior_limit h hv hu))
    rw [Real.norm_eq_abs]
    exact Projection.mean_bound hL hb _ x
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun j =>
    (Null.finiteMean_integral hL a (box j) ((Lp.memLp u).integrable (by norm_num))).symm)

omit [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem posterior_unit (hv : Bornology.IsBounded V) (hu : u ∈ localSpace μ V)
    (he : u =ᵐ[μ.toMeasure] fun _ => 1) (x : Site → P.menu.A) :
    posterior μ K u x = 1 := by
  refine tendsto_nhds_unique (posterior_limit h hv hu x) (tendsto_const_nhds.congr fun j => ?_)
  rw [mean,eq_div_iff (mass_pos hL μ _ x).ne',one_mul,mass]
  refine integral_congr_ae ?_
  filter_upwards [he] with X hX
  simp only [hX,one_mul]

omit hL [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A] in
theorem posterior_combine {k : ℕ} (hk : 10 ≤ k) (hu : u ∈ localSpace μ (inside 1))
    (hv : Bornology.IsBounded V) (hG : G ∈ localSpace μ V)
    (hw : Bornology.IsBounded W) (hH : H ∈ localSpace μ W)
    (he : H =ᵐ[μ.toMeasure] fun X => u X * G X)
    (ho : G ∈ localSpace μ (outside (8*(k:ℝ))))
    (hA : 0 < A) (hB : 0 < B) (h₁ : ∀ᵐ X ∂μ.toMeasure, |u X| ≤ A)
    (h₂ : ∀ᵐ X ∂μ.toMeasure, |G X| ≤ B) (x : Site → P.menu.A) :
    |posterior μ K H x - posterior μ K u x * posterior μ K G x| ≤
      A*B*(3*Reach.budget (k/2) (box (2*k)) (box (2*k))) := by
  have hk' : 10 ≤ (k:ℝ) := by exact_mod_cast hk
  have hr : (1:ℝ) ≤ (k:ℝ)/4 := by linarith
  have ht := (posterior_limit h hw hH x).sub
    ((posterior_limit h bounded_unit hu x).mul (posterior_limit h hv hG x))
  apply le_of_tendsto ht.abs
  filter_upwards [eventually_subset_box (box (2*k))] with j hj
  change box (2*k) ⊆ box j at hj
  have hm : mean μ K (box j) x H =
      (∫ X, u X * G X * Lift.record K (box j) x X ∂μ.toMeasure) / mass μ K (box j) x := by
    rw [mean]
    exact congrArg (· / _) (integral_congr_ae (he.mono fun _ hh => congrArg (· * _) hh))
  rw [hm]
  exact Null.covariance_bound h hk hr hj x u G hu ho hA hB h₁ h₂

end UniqueCFT.Radial.Mark
end
