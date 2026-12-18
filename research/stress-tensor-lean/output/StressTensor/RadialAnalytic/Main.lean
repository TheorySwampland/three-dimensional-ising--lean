module

public import StressTensor.RadialAnalytic.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Local real analyticity of translated radial eigenmodes in all
spatial directions jointly. Each coordinate is introduced by inserting
a variable dilation between two fixed embeddings of the unit ball.
The dilation ratio is one half at the base point. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {w : Space μ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem insert_axis (hw : Mode hcf.1 d w) (i : Fin 3)
    {u : E → Point 2} (hu : ContinuousAt u 0) (hz : u 0 = 0)
    (hf : AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (u x)) 0)
    {q : E → ℝ} (hq : AnalyticAt ℝ q 0) (hp : q 0 = 1/2) :
    AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w
      (((q x)/4-1/8) • axis i + ((q x)/4) • u x)) 0 := by
  let b : Point 2 := (1/2:ℝ) • axis i
  let v : E → Point 2 := fun x => b + (1/2:ℝ) • u x
  have hb : radius b = 1/2 := by
    rw [show b = (1/2:ℝ) • axis i from rfl, radius_scale (by norm_num),radius_axis,mul_one]
  have hv : ContinuousAt v 0 := continuousAt_const.add
    ((show ContinuousAt (fun _ : E => (1/2:ℝ)) 0 from continuousAt_const).smul hu)
  have hv₀ : radius (v 0) = 1/2 := by simp [v,hz,hb]
  have hvf : AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (v x)) 0 :=
    embedded hμ hcf hw hu (by simp [hz,radius_is_norm]) hf (r := 1/2) (c := b)
      (by norm_num) (by rw [hb]; norm_num)
  have hqf := scaled hμ hcf hw hv (by rw [hv₀]; norm_num) hvf hq
    (by rw [hp]; norm_num) (by rw [hp]; norm_num)
  have hqv : ContinuousAt (fun x => q x • v x) 0 := hq.continuousAt.smul hv
  have hqv₀ : radius (q 0 • v 0) < 1 := by
    rw [hp,radius_scale (by norm_num),hv₀]; norm_num
  have hc : (1/2:ℝ) + radius (-((1/8:ℝ) • axis i)) ≤ 1 := by
    rw [radius_is_norm,WithLp.toLp_neg,norm_neg,← radius_is_norm,
      radius_scale (by norm_num),radius_axis]
    norm_num
  apply (embedded hμ hcf hw hqv hqv₀ hqf (by norm_num) hc).congr
  exact Eventually.of_forall fun x => congrArg (fieldAt hμ hcf.1 d w) (by
    unfold v b
    module)

private theorem sum_analytic (hw : Mode hcf.1 d w) (s : Finset (Fin 3))
    (f : Fin 3 → E → ℝ) (ha : ∀ i, AnalyticAt ℝ (f i) 0) (hz : ∀ i, f i 0 = 0) :
    AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (∑ i ∈ s, f i x • axis i)) 0 := by
  induction s using Finset.induction_on generalizing f with
  | empty => simpa only [Finset.sum_empty] using
      (analyticAt_const (𝕜 := ℝ) (v := fieldAt hμ hcf.1 d w 0) (x := (0:E)))
  | @insert i s hi ih =>
    let q : E → ℝ := fun x => 4*f i x + 1/2
    have hq : AnalyticAt ℝ q 0 :=
      ((analyticAt_const (v := (4:ℝ))).mul (ha i)).add (analyticAt_const (v := (1/2:ℝ)))
    have hp : q 0 = 1/2 := by simp [q,hz]
    have hn : q 0 ≠ 0 := by rw [hp]; norm_num
    let g : Fin 3 → E → ℝ := fun k x => 4*f k x / q x
    have hg (k : Fin 3) : AnalyticAt ℝ (g k) 0 :=
      ((analyticAt_const (v := (4:ℝ))).mul (ha k)).div hq hn
    have hg₀ (k : Fin 3) : g k 0 = 0 := by simp [g,hz]
    have hu : ContinuousAt (fun x => ∑ k ∈ s, g k x • axis k) 0 :=
      (s.analyticAt_fun_sum (f := fun k x => g k x • axis k)
        fun k _ => (hg k).fun_smul (analyticAt_const (v := axis k))).continuousAt
    apply (insert_axis hμ hcf hw i hu (by simp [hg₀]) (ih g hg hg₀) hq hp).congr
    filter_upwards [hq.continuousAt.eventually_ne hn] with x hx
    rw [Finset.sum_insert hi, show q x / 4 - 1/8 = f i x by unfold q; ring, Finset.smul_sum]
    have he (k : Fin 3) : (q x / 4) • g k x • axis k = f k x • axis k := by
      rw [smul_smul,show q x / 4 * g k x = f k x by unfold g; field_simp]
    simp_rw [he]

theorem fieldAt_analytic (hw : Mode hcf.1 d w) :
    AnalyticAt ℝ (fieldAt hμ hcf.1 d w) 0 := by
  have he (x : Point 2) : ∑ i, x i • axis i = x := by
    funext k
    simp [Finset.sum_apply,axis,Pi.single_apply]
  have ha (i : Fin 3) : AnalyticAt ℝ (fun x : Point 2 => x i) 0 :=
    (ContinuousLinearMap.proj i : Point 2 →L[ℝ] ℝ).analyticAt _
  simpa only [he] using sum_analytic hμ hcf hw Finset.univ _ ha (fun _ => rfl)

theorem fieldAt_line_analytic (hw : Mode hcf.1 d w) (v : Point 2) :
    AnalyticAt ℝ (fun t : ℝ => fieldAt hμ hcf.1 d w (t • v)) 0 :=
  (fieldAt_analytic hμ hcf hw).comp_of_eq
    (analyticAt_id.fun_smul (analyticAt_const (v := v))) (zero_smul ℝ v)

end StressTensor.RadialAnalytic
end
