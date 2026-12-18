module

public import StressTensor.Cone.Bounded
public import StressTensor.Color.Append
import IsingI.Moments
import UniqueCFT.Lattice.Mirror.Translate
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Positivity for continuum probes multiplied by any bounded nonnegative
observable of the folded amplitudes. The second moment absorbs the error
in cutting off a field polynomial on the lattice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory UniqueCFT UniqueCFT.Coupling UniqueCFT.Transfer UniqueCFT.Mixing
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.Route
open scoped Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {r : Realization ν p a μ} {F : TemperedField → ℝ} {M : ℝ}
    {m : ℕ} {c : Fin m → Fin 4} {f : Fin m → RealTest}

theorem continuous_word (c : Fin m → Fin 4) (f : Fin m → RealTest) : Continuous (word c f) :=
  continuous_finsetProd _ fun _ _ => continuous_eval_const _

theorem continuous_clip (b : ℝ) : Continuous (clip b) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem word_square_limit (hμ : IsSubsequentialScalingLimit ν p a μ)
    (c : Fin m → Fin 4) (f : Fin m → RealTest) :
    Tendsto (fun n => ∫ σ, word c f (normalizedMagnetization ν p (a n) σ)^2 ∂ν.val.toMeasure)
      atTop (𝓝 (∫ ω, word c f ω ^2 ∂μ.toMeasure)) := by
  let u := fun i => test (c i) (f i)
  have ht : Tendsto (fun n => ∫ ω, word c f ω ^2 ∂(normalizedFieldLaw ν p (a n)).toMeasure)
      atTop (𝓝 (∫ ω, word c f ω ^2 ∂μ.toMeasure)) := by
    simpa only [mixedMoment,word,reading,u,Fin.prod_univ_add (a := m) (b := m),
      Fin.append_left,Fin.append_right,sq] using
      ((IsingI.mixed_moments_converge ν p a μ hμ).1 _ (Fin.append u u)).2.2
  refine ht.congr fun n => ?_
  rw [normalizedFieldLaw,ProbabilityMeasure.toMeasure_map]
  exact integral_map (normalized_measurable ν p (hμ.1.1 n)).aemeasurable
    ((continuous_word c f).pow 2).aestronglyMeasurable

private theorem lattice_cut {X W : SpinConfiguration → ℝ}
    (hX : InfiniteGood coordinate X) (hw : ReadsSquares coordinate W)
    (hb : ∀ σ, W σ ∈ Set.Icc 0 M) (ν : CriticalState) {b : ℝ} (h : 0 < b) :
    0 ≤ (∫ σ, clip b (X σ) * W σ ∂ν.val.toMeasure) +
      (M/b) * ∫ σ, X σ ^ 2 ∂ν.val.toMeasure := by
  obtain ⟨S,hs⟩ := hX.finite
  obtain ⟨T,ht⟩ := hw.finite
  have hg : SpinLocal S (fun σ => clip b (X σ)) :=
    fun σ τ e => congrArg (clip b) (hs σ τ e)
  have h1 := (hg.product ht).integrable ν.val
  have h2 := (hs.square.integrable ν.val).const_mul (M / b)
  rw [← integral_const_mul,← integral_add h1 h2]
  exact (hX.nonneg ν coordinateEdges hw (fun σ => (hb σ).1)).trans
    (integral_mono ((hs.product ht).integrable ν.val) (h1.add h2)
      (fun σ => clip_weighted h (hb σ) _))

theorem Observed.positive (h : Observed r F) (hF : AEStronglyMeasurable F μ.toMeasure)
    (hM : 0 ≤ M) (hb : ∀ᵐ ω ∂μ.toMeasure, F ω ∈ Set.Icc 0 M)
    (c : Fin m → Fin 4) (hf : ∀ i, Probe (f i)) :
    0 ≤ ∫ ω, word c f ω * F ω ∂μ.toMeasure := by
  obtain ⟨W,hw,hw',ht⟩ := h.bounded hM hb
  have hm := word_square_limit r.limit c f
  have hp (b : ℝ) (hb' : 0 < b) :
      0 ≤ (∫ ω, clip b (word c f ω) * F ω ∂μ.toMeasure) +
        (M/b) * ∫ ω, word c f ω ^2 ∂μ.toMeasure := by
    let g : TemperedField →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _
      ((continuous_clip b).comp (continuous_word c f)) b
      (fun ω => (Real.norm_eq_abs _).le.trans (clip_bound hb'.le _))
    exact ge_of_tendsto ((bounded_limit hF hw hw' ht g).add (hm.const_mul (M/b)))
      (.of_forall fun n => lattice_cut (word_good ν p (r.limit.1.1 n) c hf) (hw n) (hw' n) ν hb')
  have hc : Tendsto (fun n : ℕ => ∫ ω, clip n (word c f ω) * F ω ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, word c f ω * F ω ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω => |word c f ω| * M)
      (fun n => ((continuous_clip n).comp (continuous_word c f)).aestronglyMeasurable.mul hF)
      (((word_memLp r.limit c f).integrable (by norm_num)).abs.mul_const M) ?_ ?_
    · intro n
      filter_upwards [hb] with ω hω
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hω.1]
      exact mul_le_mul (clip_abs _ (Nat.cast_nonneg n)) hω.2 hω.1 (abs_nonneg _)
    · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
      filter_upwards [clip_eventually (word c f ω)] with n hn
      rw [hn]
  have hz := (tendsto_const_nhds (x := M)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := hc.add (hz.mul_const (∫ ω, word c f ω ^2 ∂μ.toMeasure))
  rw [zero_mul,add_zero] at he
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  exact hp n (by exact_mod_cast hn)

end StressTensor.Cone
end
