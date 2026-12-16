module

public import UniqueCFT.Analysis.Rigidity.ParametricOrder
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Find

/-! Radial order along an analytic support. At a detecting point,
a coefficient undetected by nearby observed parameters vanishes on
an entire neighborhood of the zero section, in every direction.
This supplies a single integer order for all transverse charts. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric Hadamard
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : Set E} {a : E}
    {v : E × F → ℝ}

def radial (v : E × F → ℝ) (x : (E × F) × ℝ) : ℝ := v (x.1.1,x.2 • x.1.2)

theorem analytic_radial (hv : AnalyticAt ℝ v (a,0)) (u : F) :
    AnalyticAt ℝ (radial v) ((a,u),0) := by
  have hf : AnalyticAt ℝ (fun x : (E × F) × ℝ => x.1.1) ((a,u),0) :=
    analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun x : (E × F) × ℝ => x.1.2) ((a,u),0) :=
    analyticAt_snd.comp analyticAt_fst
  exact hv.comp_of_eq (hf.prod (analyticAt_snd.smul hs)) (by simp)

omit [NormedSpace ℝ E] in
theorem radial_zero (hz : ∀ᶠ x in 𝓝 ((a,(0:F)),(0:ℝ)), radial v x = 0) :
    ∀ᶠ x in 𝓝 (a,(0:F)), v x = 0 := by
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp hz
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have hu : ((a,(0:F)),t) ∈ ball ((a,(0:F)),(0:ℝ)) r := by
    rw [← ball_prod_same]
    refine ⟨mem_ball_self hr,?_⟩
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ht]
    exact half_lt_self hr
  have hs : Tendsto (fun p : E × F => ((p.1,t⁻¹ • p.2),t))
      (𝓝 (a,(0:F))) (𝓝 ((a,(0:F)),t)) := by
    have hc : Continuous (fun p : E × F => ((p.1,t⁻¹ • p.2),t)) :=
      (continuous_fst.prodMk (continuous_const.smul continuous_snd)).prodMk continuous_const
    simpa only [smul_zero] using hc.tendsto (a,(0:F))
  filter_upwards [hs.eventually (isOpen_ball.eventually_mem hu)] with x hx
  simpa only [radial,smul_inv_smul₀ ht.ne',Prod.mk.eta] using he _ hx

def Visible (A : Set E) (a : E) (v : E × F → ℝ) (n : ℕ) : Prop :=
  ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ u : F, coeff (radial v) n (y,u) ≠ 0

theorem flat_coeff (hv : AnalyticAt ℝ v (a,0)) (hd : Detects A a) {n : ℕ}
    (hn : ¬Visible A a v n) :
    ∀ᶠ y in 𝓝 a, ∀ u : F, coeff (radial v) n (y,u) = 0 := by
  have ha : ∀ᶠ y in 𝓝 a, AnalyticAt ℝ v (y,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hv.eventually_analyticAt
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp ha
  filter_upwards [ball_mem_nhds a hr] with y hy u
  let f (x : E) := coeff (radial v) n (x,u)
  have hf : AnalyticOnNhd ℝ f (ball a r) :=
    fun x hx => (analytic_coeff (analytic_radial (hu x hx) u) n).comp
      (x := x) (f := fun x => (x,u)) (analyticAt_id.prod analyticAt_const)
  have hh : ∀ᶠ x in 𝓝 a, f x = 0 := by
    apply hd f (hf a (mem_ball_self hr))
    unfold Visible at hn
    filter_upwards [not_frequently.mp hn] with z hz h
    exact not_ne_iff.mp fun h' => hz ⟨h,u,h'⟩
  exact hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball_self hr) hh hy

theorem radial_order (hv : AnalyticAt ℝ v (a,0)) (hd : Detects A a)
    (hz : ¬∀ᶠ x in 𝓝 (a,(0:F)), v x = 0) :
    ∃ n, Visible A a v n ∧
      ∀ᶠ y in 𝓝 a, ∀ k < n, ∀ u : F, coeff (radial v) k (y,u) = 0 := by
  classical
  have hh : ∃ n, Visible A a v n := by
    by_contra hn
    apply hz
    apply radial_zero
    apply zero_germ (analytic_radial hv 0)
    intro n
    have he := flat_coeff hv hd (fun h => hn ⟨n,h⟩ : ¬Visible A a v n)
    have ht : Tendsto Prod.fst (𝓝 (a,(0:F))) (𝓝 a) := continuous_fst.tendsto _
    exact (ht.eventually he).mono fun x hx => hx x.2
  refine ⟨Nat.find hh,Nat.find_spec hh,?_⟩
  simp only [← Finset.mem_range]
  exact (eventually_all_finset _).mpr fun i hi =>
    flat_coeff hv hd (Nat.find_min hh (Finset.mem_range.mp hi))

end UniqueCFT.Rigidity.Newton
end
