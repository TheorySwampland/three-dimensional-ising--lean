module

public import UniqueCFT.Lattice.Report.TileMoment
public import UniqueCFT.Lattice.Report.Observation
import IsingI.Moments
import Mathlib.Tactic.Linarith

/-! A single smooth finite window vector approximates the full tile
report. The same vector works throughout the chosen field neighborhood
and is read only on the original sensed tiles. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter Sharp QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (translationSite)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {K : CorrelationKernel}
  {h ρ ε : ℝ}

private theorem coordinate_bound {I : Type} [Fintype I] (x : EuclideanSpace ℝ I) :
    ‖x‖ ≤ ∑ i, |x i| := by
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_iff]
  simp only [Real.norm_eq_abs]
  exact ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,
    Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _⟩

private theorem norm_mean_le {I : Type} [Fintype I] {f : SpinConfiguration → EuclideanSpace ℝ I}
    {S : Finset Site} (hf : Transfer.Reads S f)
    (h : ∀ i, (∫ σ, |f σ i| ∂ν.val.toMeasure) ≤ ε) :
    (∫ σ, ‖f σ‖ ∂ν.val.toMeasure) ≤ Fintype.card I * ε := by
  have h₁ : Mixing.SpinLocal S (fun σ => ‖f σ‖) := fun σ τ he => congrArg norm (hf σ τ he)
  have h₂ (i : I) : Mixing.SpinLocal S (fun σ => |f σ i|) :=
    fun σ τ he => congrArg abs (congrFun (congrArg WithLp.ofLp (hf σ τ he)) i)
  refine (integral_mono (h₁.integrable _)
    (integrable_finsetSum _ fun i _ => (h₂ i).integrable _) (fun σ => coordinate_bound (f σ))).trans ?_
  rw [integral_finsetSum _ fun i _ => (h₂ i).integrable _]
  exact (Finset.sum_le_sum fun i _ => h i).trans_eq (by simp)

theorem reads_smooth_tiles (ν : CriticalState) (p : NormalizationTest)
    (T : Finset Site) {a : ℝ} (ha : 0 < a) (hh : 0 < h) (c : ℝ) {g : ↥T → RealTest}
    (hg : ∀ k, tsupport ⇑(g k) ⊆ {x | translationSite h x = k.val}) :
    Transfer.Reads (sensed T a h) (fun σ => WithLp.toLp 2 (fun k : ↥T =>
      c * normalizedMagnetization ν p a σ (g k))) := by
  intro σ τ he
  apply congrArg (WithLp.toLp 2)
  funext k
  rw [normalized_on_tile ν p ha hh (hg k), normalized_on_tile ν p ha hh (hg k)]
  refine congrArg (c * ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun i hi => ?_))
  have hi' := he i (Finset.mem_biUnion.mpr ⟨_, k.property, hi⟩)
  simp only [spinValue, hi']

theorem exists_smooth_tiles (ν : CriticalState) (p : NormalizationTest) {R : ℝ}
    (hk : RepresentsSeparatedMoments μ K) (T : Finset Site)
    (hh : 0 < h) (hρ : 0 < ρ) (he : 0 < ε)
    (hs : ∀ k : ↥T, {x | translationSite h x = k.val} ⊆ Metric.ball 0 R) :
    ∃ W : TemperedField → EuclideanSpace ℝ ↥T, Continuous W ∧ WindowVector R W ∧
      ∀ᶠ a in atField ν p μ, ∀ ha : 0 < a,
        Transfer.Reads (sensed T a h) (W ∘ normalizedMagnetization ν p a) ∧
        (∫ σ, ‖tileSignal ν T ha hh (ρ / a) σ -
            W (normalizedMagnetization ν p a σ)‖ ∂ν.val.toMeasure) ≤ ε := by
  let δ := ε / ((Fintype.card ↥T : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  choose g hc hg ht using fun k : ↥T => exists_scaled_tile_test ν p hk hh hρ k.val hd
  let c := limitFactor K ρ (h ^ 3)
  let W : TemperedField → EuclideanSpace ℝ ↥T :=
    fun ω => WithLp.toLp 2 fun k => c * ω (g k)
  have hw : Continuous W :=
    (PiLp.continuous_toLp 2 (fun _ : ↥T => ℝ)).comp
      (continuous_pi fun k => (continuous_eval_const (g k)).const_mul c)
  have hpos : ∀ᶠ a in atField ν p μ, 0 < normalization ν p a :=
    eventually_atField fun _ ha => IsingI.eventually_normalization_pos ν p ha.1
  refine ⟨W, hw, ⟨c, g, fun i => ⟨hc i, (hg i).trans (hs i)⟩, fun _ => rfl⟩, ?_⟩
  filter_upwards [hpos, eventually_all.mpr ht] with a hn hb ha
  have hr : Transfer.Reads (sensed T a h) (W ∘ normalizedMagnetization ν p a) :=
    reads_smooth_tiles ν p T ha hh c hg
  have hs := reads_tileSignal ν T ha hh (ρ / a)
  refine ⟨hr, ?_⟩
  let f := fun σ => tileSignal ν T ha hh (ρ / a) σ - W (normalizedMagnetization ν p a σ)
  have hf : Transfer.Reads (sensed T a h) f :=
    fun σ τ heq => congrArg₂ (· - ·) (hs σ τ heq) (hr σ τ heq)
  have hδ : (Fintype.card ↥T : ℝ) * δ ≤ ε := by
    apply (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd.le).trans
    exact (mul_div_cancel₀ _ (by positivity : (Fintype.card ↥T : ℝ) + 1 ≠ 0)).le
  refine (norm_mean_le hf ?_).trans hδ
  intro k
  have hx (σ) : f σ k = traceFactor ν p a (ρ / a) (tile a h k.val).card *
      windowSpin ν p a (tile a h k.val) σ - c * normalizedMagnetization ν p a σ (g k) := by
    have h₀ := cellSignal_window ha hn (ρ / a) (tileLabel T ha hh) σ k
    rw [tileLabel_sites] at h₀
    exact congrArg (· - c * normalizedMagnetization ν p a σ (g k)) h₀
  simp_rw [hx]
  exact hb k

end UniqueCFT.Report
end
