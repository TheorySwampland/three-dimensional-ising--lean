module

public import UniqueCFT.Lattice.Reserve.WindowOdds
public import UniqueCFT.Lattice.Reserve.Event

/-!
# Product comparison between separated local fields

For arbitrary finite lists of events, the same odds inequality holds as
for finite spin cylinders. Adjoining the sure event gives both directions
of the comparison with the product of the marginals.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling

open Set MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Mixing
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {U V : Set (Point 2)} {ι κ : Type*} [Fintype ι] [Fintype κ]

namespace Reserve

private theorem indicator_approximation {s : Set TemperedField}
    (hs : MeasurableSet[localField U] s) (μ : FieldLaw) :
    ∃ x : ℕ → Lp ℝ 2 μ.toMeasure, (∀ j, x j ∈ Cylinder.functions U μ.toMeasure) ∧
      Tendsto (fun j => |x j|) atTop
        (𝓝 (indicatorConstLp 2 (localField_le U s hs) (measure_ne_top μ.toMeasure s) (1 : ℝ))) := by
  let y := indicatorConstLp 2 (localField_le U s hs) (measure_ne_top μ.toMeasure s) (1 : ℝ)
  have h : y ∈ closure (Cylinder.functions U μ.toMeasure : Set (Lp ℝ 2 μ.toMeasure)) :=
    Cylinder.total U μ.toMeasure
      (mem_lpMeas_indicatorConstLp (localField_le U) hs _)
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp h
  have hc : Continuous (fun v : Lp ℝ 2 μ.toMeasure => |v|) := continuous_id.sup continuous_id.neg
  have ha : Tendsto (fun n => |x n|) atTop (𝓝 |y|) := (hc.tendsto y).comp ht
  rw [show |y| = y from abs_indicator _] at ha
  exact ⟨x, hx, ha⟩

private theorem cylinder_rep {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ Cylinder.functions U μ.toMeasure) :
    ∃ F, Window U F ∧ x =ᵐ[μ.toMeasure] F := by
  obtain ⟨ι, hi, f, G, C, hG, hC, he⟩ := hx
  exact ⟨_, ⟨ι, hi, f, G, C, hG, hC, rfl⟩, he⟩

theorem exists_event_odds (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : Bornology.IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (s : ι → Set TemperedField) (t : κ → Set TemperedField),
      (∀ i, MeasurableSet[localField U] (s i)) → (∀ j, MeasurableSet[localField V] (t j)) →
      CrossRatioBound (fun i j => μ.toMeasure.real (s i ∩ t j)) C := by
  obtain ⟨C, hC, hc⟩ := exists_window_odds (ι := ι) (κ := κ) hμ hU hsep
  refine ⟨C, hC, ?_⟩
  intro s t hs ht
  choose x hx hl using fun i => indicator_approximation (hs i) μ
  choose y hy hr using fun j => indicator_approximation (ht j) μ
  apply CrossRatioBound.of_tendsto (l := atTop)
    (P := fun n i j => ⟪|x i n|, |y j n|⟫)
  · intro i j
    simpa only [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one] using
      (hl i).inner (𝕜 := ℝ) (hr j)
  · apply Eventually.of_forall
    intro n
    choose F hf he using fun i => cylinder_rep (μ := μ) (hx i n)
    choose H hh he' using fun j => cylinder_rep (μ := μ) (hy j n)
    have hm (i j) : ⟪|x i n|, |y j n|⟫ = ∫ ω, |F i ω| * |H j ω| ∂μ.toMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_abs (x i n), Lp.coeFn_abs (y j n), he i, he' j]
        with ω h₁ h₂ h₃ h₄
      rw [Real.inner_apply, h₁, h₂, h₃, h₄, mul_comm]
    simp_rw [hm]
    exact hc F H hf hh

end Reserve

theorem exists_separated_events (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hU : Bornology.IsBounded U) (hsep : ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ U, ∀ y ∈ V, d ≤ dist x y) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s t, MeasurableSet[localField U] s →
      MeasurableSet[localField V] t →
      (μ.toMeasure.real s * μ.toMeasure.real t ≤ C * μ.toMeasure.real (s ∩ t)) ∧
      (μ.toMeasure.real (s ∩ t) ≤ C * (μ.toMeasure.real s * μ.toMeasure.real t)) := by
  obtain ⟨C, hC, hc⟩ := Reserve.exists_event_odds (ι := Bool) (κ := Bool) hμ hU hsep
  refine ⟨C, hC, ?_⟩
  intro s t hs ht
  have h := hc (fun i => if i then s else univ) (fun j => if j then t else univ)
    (by intro i; cases i; exact @MeasurableSet.univ _ (localField U); exact hs)
    (by intro j; cases j; exact @MeasurableSet.univ _ (localField V); exact ht)
  simpa using And.intro (h true false false true) (h true false true false)

end UniqueCFT.Coupling

end
