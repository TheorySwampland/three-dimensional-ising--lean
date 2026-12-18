module

public import StressTensor.Local.Fourier.Weak
public import StressTensor.Local.Fourier.Direction
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.MagneticLimit
import Mathlib.Analysis.Calculus.MeanValue

/-! First variations of the observed cosine for a smooth path of test
functions in a common compact window. The argument uses the actual
magnetic witness in its own normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter Matrix MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local
open scoped Topology ContDiff

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {M : ℕ} {f g : RealTest} {A : Tensor}

open Metric

theorem pairs (h : IsFieldLimit ν (𝓝[>] 0) id z μ) : NonnegFieldPairs μ := by
  intro a b ha hb
  have ht := (h.2 2 ![a,b]).2.2
  have hn : 0 ≤ mixedMoment μ ![a,b] := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    have he (i : Fin 2) (x : Point 2) : |(0 : RealTest) x| ≤ ![a,b] i x := by
      fin_cases i
      · simpa using ha x
      · simpa using hb x
    exact (abs_nonneg _).trans
      (Ward.compare_moment ν ht (z t) (f := fun _ => 0) (g := ![a,b]) he)
  simpa only [mixedMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] using hn

variable {P : ℝ → RealTest}

/-- Uniform linearization on a compact observation region. -/
theorem uniform (hs : ContDiff ℝ 1 (fun q : ℝ × Point 2 => P q.1 q.2))
    (hz : P 0 = f) (hd : ∀ x : Point 2, HasDerivAt (fun t => P t x) (g x) 0)
    {K : Set (Point 2)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, |P t y - (f y + t * g y)| ≤ ε * |t| := by
  let F (q : ℝ × Point 2) := P q.1 q.2
  let D (q : ℝ × Point 2) := fderiv ℝ F q (1, 0)
  have hD : Continuous D := (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder (t : ℝ) (y : Point 2) : HasDerivAt (fun s => P s y) (D (t,y)) t := by
    have hline : HasDerivAt (fun s : ℝ => (s,y)) (1,0) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
    exact ((hs.differentiable (by simp) (t,y)).hasFDerivAt).comp_hasDerivAt t hline
  have h₀ (y : Point 2) : D (0,y) = g y := (hder 0 y).unique (hd y)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ K, ‖D (t,y) - D (0,y)‖ ≤ ε := by
    apply eventually_on_compact_fiber hK
    intro y _
    have he : Continuous (fun q : ℝ × Point 2 => ‖D q - D (0,q.2)‖) :=
      (hD.sub (hD.comp (continuous_const.prodMk continuous_snd))).norm
    exact ((he.tendsto (0,y)).eventually
      (gt_mem_nhds (show ‖D (0,y) - D (0,y)‖ < ε by simpa))).mono fun _ h => h.le
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht y hy
  have hbound := (convex_ball (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => P s y - s * D (0,y)) (f' := fun s => D (s,y) - D (0,y))
    (fun s _ => ((hder s y).sub (((hasDerivAt_id' s).mul_const (D (0,y))).congr_deriv
      (one_mul _))).hasDerivWithinAt)
    (fun _ hs' => hu hs' y hy) (mem_ball_self hr) ht
  rw [← h₀,add_comm (f y),← sub_sub]
  simpa only [hz,zero_mul,sub_zero,Real.norm_eq_abs] using hbound

theorem pairing_zero (h : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hs : ContDiff ℝ 1 (fun q : ℝ × Point 2 => P q.1 q.2))
    (hz : P 0 = f) (hd : ∀ x : Point 2, HasDerivAt (fun t => P t x) (g x) 0)
    {r : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y : Point 2, r < ‖y‖ → P t y = 0)
    (hi : ∀ t : ℝ, fieldCosine μ (P t) = fieldCosine μ f) :
    Fourier.pairing μ f g = 0 := by
  let b : ContDiffBump (0 : Point 2) := ⟨r,r+1,hr,lt_add_one r⟩
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have err {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ t in 𝓝 (0:ℝ), ∀ y, |P t y - (f y + t * g y)| ≤ ε * |t| * χ y := by
    filter_upwards [hb,uniform hs hz hd (isCompact_closedBall 0 r) hε] with t ht he y
    by_cases hy : y ∈ closedBall (0 : Point 2) r
    · rw [show χ y = 1 from b.one_of_mem_closedBall hy,mul_one]
      exact he y hy
    have hne : r < ‖y‖ := by simpa using hy
    have hn : (fun t => P t y) =ᶠ[𝓝 (0:ℝ)] fun _ => 0 := hb.mono fun _ h' => h' y hne
    have hgy := (hd y).unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq hn)
    have hfy : f y = 0 := hz ▸ hb.self_of_nhds y hne
    rw [ht y hne,hgy,hfy,mul_zero,add_zero,sub_zero,abs_zero]
    exact mul_nonneg (mul_nonneg hε.le (abs_nonneg _)) b.nonneg
  have hi' := Ward.integrable_products h
  let B := 1 + ∫ φ : TemperedField, (φ χ)^2 ∂μ.toMeasure
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _ => sq_nonneg _)
  have hlim : Tendsto (fun t : ℝ =>
      t⁻¹ * (fieldCosine μ (f + t • g) - fieldCosine μ f)) (𝓝[≠] 0) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hδ : 0 < ε/2/B := by positivity
    filter_upwards [self_mem_nhdsWithin,(err hδ).filter_mono nhdsWithin_le_nhds] with t ht he
    have ht' : 0 < |t| := abs_pos.mpr ht
    rw [Real.dist_eq,sub_zero,abs_mul,abs_inv,inv_mul_lt_iff₀ ht',abs_sub_comm,← hi t]
    calc
      _ ≤ (ε/2/B * |t|) * B :=
        (pairs h).cosine_error hi' (mul_pos hδ ht') (v := f + t • g) he
      _ = |t| * (ε/2) := by field_simp
      _ < |t| * ε := mul_lt_mul_of_pos_left (half_lt_self hε) ht'
  have hder := (hasDerivAt_fieldCosine_line hi' f g).tendsto_slope_zero
  simp only [zero_add,zero_smul,add_zero,smul_eq_mul] at hder
  exact neg_eq_zero.mp (tendsto_nhds_unique hder hlim)

end StressTensor.Primary.Rotation
end
