module

public import UniqueCFT.Lattice.Reserve.Window
public import Mathlib.MeasureTheory.Function.LpOrder

/-! A closed L² inequality extends the lower bound to arbitrary local events. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Reserve

open Set MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {μ : Measure TemperedField} [IsFiniteMeasure μ] {U V : Set (Point 2)}

def one (μ : Measure TemperedField) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1

def lowerSet (μ : Measure TemperedField) [IsFiniteMeasure μ] :
    Set (Lp ℝ 2 μ × Lp ℝ 2 μ) :=
  {p | ⟪one μ, |p.1|⟫ * ⟪one μ, |p.2|⟫ ≤ 2 * ⟪|p.1|, |p.2|⟫}

theorem closed_lowerSet (μ : Measure TemperedField) [IsFiniteMeasure μ] :
    IsClosed (lowerSet μ) := by
  have hf : Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ => |p.1|) :=
    continuous_fst.sup continuous_fst.neg
  have hg : Continuous (fun p : Lp ℝ 2 μ × Lp ℝ 2 μ => |p.2|) :=
    continuous_snd.sup continuous_snd.neg
  have hc : Continuous (fun _ : Lp ℝ 2 μ × Lp ℝ 2 μ => one μ) := continuous_const
  exact isClosed_le ((hc.inner (𝕜 := ℝ) hf).mul (hc.inner (𝕜 := ℝ) hg))
    (continuous_const.mul (hf.inner hg))

theorem lowerSet_of_ae {x y : Lp ℝ 2 μ} {F H : TemperedField → ℝ} (hx : x =ᵐ[μ] F)
    (hy : y =ᵐ[μ] H) (h : Lower μ (fun ω => |F ω|) (fun ω => |H ω|)) :
    (x, y) ∈ lowerSet μ := by
  have h₁ : ⟪one μ, |x|⟫ = ∫ ω, |F ω| ∂μ := by
    rw [one, L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    exact integral_congr_ae ((Lp.coeFn_abs x).trans (hx.fun_comp (|·|)))
  have h₂ : ⟪one μ, |y|⟫ = ∫ ω, |H ω| ∂μ := by
    rw [one, L2.inner_indicatorConstLp_one, Measure.restrict_univ]
    exact integral_congr_ae ((Lp.coeFn_abs y).trans (hy.fun_comp (|·|)))
  have h₃ : ⟪|x|, |y|⟫ = ∫ ω, |F ω| * |H ω| ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_abs x, Lp.coeFn_abs y, hx, hy] with ω h₁ h₂ h₃ h₄
    rw [Real.inner_apply, h₁, h₂, h₃, h₄, mul_comm]
  change ⟪one μ, |x|⟫ * ⟪one μ, |y|⟫ ≤ 2 * ⟪|x|, |y|⟫
  rwa [h₁, h₂, h₃]

theorem lowerSet_of_windows (h : ∀ F H, Window U F → Window V H →
    Lower μ (fun ω => |F ω|) (fun ω => |H ω|)) {x y : Lp ℝ 2 μ}
    (hx : x ∈ lpMeas ℝ ℝ (localField U) 2 μ) (hy : y ∈ lpMeas ℝ ℝ (localField V) 2 μ) :
    (x, y) ∈ lowerSet μ := by
  have hxy : (x, y) ∈ closure ((Cylinder.functions U μ : Set (Lp ℝ 2 μ)) ×ˢ
      (Cylinder.functions V μ : Set (Lp ℝ 2 μ))) := by
    rw [closure_prod_eq]
    exact ⟨Cylinder.total U μ hx, Cylinder.total V μ hy⟩
  refine closure_minimal ?_ (closed_lowerSet μ) hxy
  rintro ⟨v, w⟩ ⟨⟨ι, hi, f, F, C, hF, hC, hv⟩, ⟨κ, hk, g, H, D, hH, hD, hw⟩⟩
  exact lowerSet_of_ae hv hw (h _ _ ⟨ι, hi, f, F, C, hF, hC, rfl⟩
    ⟨κ, hk, g, H, D, hH, hD, rfl⟩)

theorem abs_indicator {s : Set TemperedField} (hs : MeasurableSet s) :
    |indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℝ)| =
      indicatorConstLp 2 hs (measure_ne_top μ _) (1 : ℝ) := by
  apply abs_of_nonneg
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [@indicatorConstLp_coeFn _ _ _ 2 μ _ s hs (measure_ne_top μ s) (1 : ℝ)]
    with ω hω
  rw [hω]
  by_cases hw : ω ∈ s <;> simp [hw]

theorem event_lower (h : ∀ F H, Window U F → Window V H →
    Lower μ (fun ω => |F ω|) (fun ω => |H ω|)) {s t : Set TemperedField}
    (hs : MeasurableSet[localField U] s) (ht : MeasurableSet[localField V] t) :
    μ.real s * μ.real t ≤ 2 * μ.real (s ∩ t) := by
  have he := lowerSet_of_windows h
    (mem_lpMeas_indicatorConstLp (localField_le U) hs (measure_ne_top μ s) (c := (1 : ℝ)))
    (mem_lpMeas_indicatorConstLp (localField_le V) ht (measure_ne_top μ t) (c := (1 : ℝ)))
  simpa only [lowerSet, Set.mem_ofPred_eq, abs_indicator, one,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Set.univ_inter] using he

theorem exists_event_lower {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {η : FieldLaw} (hμ : IsSubsequentialScalingLimit ν p a η)
    (z : Point 2) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r < R ∧ ∀ s t, MeasurableSet[localField (Metric.closedBall z r)] s →
      MeasurableSet[localField (Metric.ball z R)ᶜ] t →
      η.toMeasure.real s * η.toMeasure.real t ≤ 2 * η.toMeasure.real (s ∩ t) := by
  obtain ⟨r, hr, hs, h⟩ := exists_window_lower hμ z hR
  exact ⟨r, hr, hs, fun _ _ => event_lower h⟩

end UniqueCFT.Coupling.Reserve

end
