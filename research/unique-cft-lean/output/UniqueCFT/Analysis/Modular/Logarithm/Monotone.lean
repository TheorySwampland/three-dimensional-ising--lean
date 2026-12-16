module

public import UniqueCFT.Analysis.Modular.Limit.Calculus
public import UniqueCFT.Analysis.Modular.Logarithm.Fubini
public import UniqueCFT.Analysis.Modular.Logarithm.Score
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Order and convergence of the diagonal modular logarithm. Bounds
by two standard spaces apply both to the domain of the scalar integral
and to convergence under strong convergence of the bounded transforms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {S₀ S₁ T : StandardSubspace E} {x : E} {S : ι → StandardSubspace E} {l : Filter ι}

theorem gap_mono (h : S₀.toClosedSubmodule ≤ S₁.toClosedSubmodule)
    (x : E) {t : ℝ} (ht : 0 < t) : gap S₀ x t ≤ gap S₁ x t := by
  obtain ⟨a,b,hab,he⟩ := graph_score S₀ x ht
  have hg : Graph S₁ a b := by
    obtain ⟨z,hz,hz'⟩ := mem_mulI_iff.mp hab.2
    exact ⟨h hab.1,mem_mulI_iff.mpr ⟨z,h hz,hz'⟩⟩
  obtain ⟨c,d,_,hf⟩ := graph_score S₁ x ht
  have eq := (he a b hab).symm.trans (hf a b hg)
  simp only [sub_self,norm_zero,zero_pow two_ne_zero,mul_zero,add_zero,sub_zero] at eq
  unfold gap
  rw [eq]
  gcongr
  exact sub_le_self _ (by positivity)

theorem gap_measurable (S : StandardSubspace E) (x : E) :
    AEStronglyMeasurable (gap S x) (volume.restrict (Ioi 0)) := by
  have hm : AEStronglyMeasurable (fun z => scalarGap z.1 z.2.val)
      ((volume.restrict (Ioi (0:ℝ))).prod (spectral S x)) := by
    unfold scalarGap
    fun_prop
  refine hm.integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (gap_integral S x ht).symm

theorem entropy_mono (h : S₀.toClosedSubmodule ≤ S₁.toClosedSubmodule)
    (hi : IntegrableOn (gap S₀ x) (Ioi 0)) (hj : IntegrableOn (gap S₁ x) (Ioi 0)) :
    entropy S₀ x ≤ entropy S₁ x := by
  apply integral_mono_ae hi hj
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact gap_mono h x ht

private theorem dominated_gap (h₀ : S₀.toClosedSubmodule ≤ T.toClosedSubmodule)
    (h₁ : T.toClosedSubmodule ≤ S₁.toClosedSubmodule) (x : E) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖gap T x t‖ ≤ ‖gap S₀ x t‖ + ‖gap S₁ x t‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  simp only [Real.norm_eq_abs]
  apply abs_le.mpr
  constructor
  · linarith only [gap_mono h₀ x ht, neg_le_abs (gap S₀ x t), abs_nonneg (gap S₁ x t)]
  · linarith only [gap_mono h₁ x ht, le_abs_self (gap S₁ x t), abs_nonneg (gap S₀ x t)]

theorem integrable_gap_of_bounds (h₀ : S₀.toClosedSubmodule ≤ T.toClosedSubmodule)
    (h₁ : T.toClosedSubmodule ≤ S₁.toClosedSubmodule)
    (hi : IntegrableOn (gap S₀ x) (Ioi 0)) (hj : IntegrableOn (gap S₁ x) (Ioi 0)) :
    IntegrableOn (gap T x) (Ioi 0) :=
  (hi.norm.add hj.norm).mono' (gap_measurable _ _) (dominated_gap h₀ h₁ x)

theorem gap_tendsto (ht : StrongOp (fun i => transform (S i)) l (transform T))
    (x : E) {t : ℝ} (hp : 0 < t) :
    Tendsto (fun i => gap (S i) x t) l (𝓝 (gap T x t)) := by
  let u (r : ℝ) := max 0 (min r 1)
  let f (r : ℝ) := u r / (1 - u r + t * u r)
  have h (r : ℝ) : u r ∈ Axis :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_right _ _)⟩
  have hc : Continuous f := by
    apply Continuous.div
    · unfold u
      fun_prop
    · unfold u
      fun_prop
    exact fun r => (denominator_pos hp (h r)).ne'
  have he (A : StandardSubspace E) :
      gap A x t = (inner ℂ x (cfc f (transform A) x)).re - ‖x‖^2/(1+t) := by
    unfold gap resValue
    have he : cfc (fun s : ℝ => s / (1 - s + t * s)) (transform A) = cfc f (transform A) := by
      apply cfc_congr
      intro s hs
      have hs' := spectrum_transform A hs
      simp only [f,u,min_eq_left hs'.2,max_eq_right hs'.1]
    rw [he]
  simp_rw [he]
  exact ((Complex.continuous_re.tendsto _).comp
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (ht.cfc_transform hc x))).sub_const _

theorem entropy_tendsto [l.IsCountablyGenerated]
    (ht : StrongOp (fun i => transform (S i)) l (transform T))
    (h₀ : ∀ᶠ i in l, S₀.toClosedSubmodule ≤ (S i).toClosedSubmodule)
    (h₁ : ∀ᶠ i in l, (S i).toClosedSubmodule ≤ S₁.toClosedSubmodule)
    (hi : IntegrableOn (gap S₀ x) (Ioi 0)) (hj : IntegrableOn (gap S₁ x) (Ioi 0)) :
    Tendsto (fun i => entropy (S i) x) l (𝓝 (entropy T x)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun i => gap (S i) x) (f := gap T x)
    (fun t => ‖gap S₀ x t‖ + ‖gap S₁ x t‖) (Eventually.of_forall fun _ => gap_measurable _ _)
    ?_ (hi.norm.add hj.norm) ?_
  · filter_upwards [h₀,h₁] with i hi₀ hi₁
    exact dominated_gap hi₀ hi₁ x
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hp
    exact gap_tendsto ht x hp

end UniqueCFT.Modular.Logarithm
end
