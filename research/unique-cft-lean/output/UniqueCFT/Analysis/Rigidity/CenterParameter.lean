module

public import UniqueCFT.Analysis.Rigidity.ParameterJet
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Positivity

/-! Analytic centering in the scalar variable. For an order m+1
root the mth partial derivative has a unique nearby zero. Translating
by that zero removes the degree m coefficient on the full parameter
neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Hadamard

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E × ℝ → ℝ} {a : E} {b : E → ℝ}

def shifted (b : E → ℝ) (g : E × ℝ → ℝ) (z : E × ℝ) := g (z.1,b z.1+z.2)

theorem analytic_shifted {z : E × ℝ} (hg : AnalyticAt ℝ g (z.1,b z.1+z.2))
    (hb : AnalyticAt ℝ b z.1) : AnalyticAt ℝ (shifted b g) z :=
  hg.comp (f := fun y : E × ℝ => (y.1,b y.1+y.2)) (x := z)
    (analyticAt_fst.prod ((hb.comp (f := Prod.fst) analyticAt_fst).add analyticAt_snd))

theorem jet_shifted {z : E × ℝ} (hg : AnalyticAt ℝ g (z.1,b z.1+z.2))
    (hb : AnalyticAt ℝ b z.1) (n : ℕ) :
    jet (shifted b g) n z = jet g n (z.1,b z.1+z.2) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have hl := vertical (analytic_jet (analytic_shifted hg hb) n)
    have hr := (vertical (analytic_jet hg n)).comp_const_add (b z.1) z.2
    have ht : Tendsto (fun t : ℝ => (z.1,b z.1+t)) (𝓝 z.2) (𝓝 (z.1,b z.1+z.2)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.add tendsto_id)
    exact hl.unique (hr.congr_of_eventuallyEq
      ((ht.eventually hg.eventually_analyticAt).mono fun t ht => ih (z := (z.1,t)) ht hb))

variable [FiniteDimensional ℝ E]

theorem solve (hg : AnalyticAt ℝ g (a,0)) (hz : g (a,0) = 0)
    (hd : normal g (a,0) ≠ 0) :
    ∃ b : E → ℝ, AnalyticAt ℝ b a ∧ b a = 0 ∧
      (∀ᶠ y in 𝓝 a, g (y,b y) = 0) ∧
      (∀ᶠ z in 𝓝 (a,(0:ℝ)), g z = 0 → b z.1 = z.2) := by
  let x := (a,(0:ℝ))
  let H (z : E × ℝ) := (z.1,g z)
  let L := (ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ g x)
  have he : H x = x := Prod.ext rfl hz
  have hi : Function.Injective L := by
    have hk (z : E × ℝ) (h : L z = 0) : z = 0 := by
      have h₁ : z.1 = 0 := congrArg Prod.fst h
      have h₂ : fderiv ℝ g x z = 0 := congrArg Prod.snd h
      have h₃ : z = z.2 • ((0:E),(1:ℝ)) := Prod.ext (by simp [h₁]) (by simp)
      rw [h₃,map_smul,smul_eq_mul] at h₂
      exact Prod.ext h₁ ((mul_eq_zero.mp h₂).resolve_right hd)
    exact fun z y h => sub_eq_zero.mp (hk _ (by rw [map_sub,h,sub_self]))
  let e := (L.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  have ha : AnalyticAt ℝ H x := analyticAt_fst.prod hg
  have hL : HasFDerivAt H (e : E × ℝ →L[ℝ] E × ℝ) x :=
    (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.prodMk hg.differentiableAt.hasFDerivAt
  have hs := (ha.contDiffAt (n := 1)).hasStrictFDerivAt hL one_ne_zero
  let Q := hs.localInverse H e x
  have hQ : AnalyticAt ℝ Q (H x) :=
    (hs.toOpenPartialHomeomorph H).analyticAt_symm' hs.mem_toOpenPartialHomeomorph_source ha
      (i := e) hL.fderiv
  rw [he] at hQ
  have ht : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 x) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  let c (y : E) := (Q (y,0)).2
  refine ⟨c,analyticAt_snd.comp (hQ.comp (f := fun y : E => (y,0)) (x := a)
    (analyticAt_id.prod analyticAt_const)),?_,?_,?_⟩
  · have h₀ : Q x = x := (congrArg Q he).symm.trans hs.localInverse_apply_image
    exact congrArg Prod.snd h₀
  · have hr : ∀ᶠ z in 𝓝 x, H (Q z) = z := by rw [← he]; exact hs.eventually_right_inverse
    filter_upwards [ht.eventually hr] with y hy
    have h₁ : (Q (y,0)).1 = y := congrArg Prod.fst hy
    have h₂ : g (Q (y,0)) = 0 := congrArg Prod.snd hy
    have h₃ : (y,c y) = Q (y,0) := Prod.ext h₁.symm rfl
    rwa [h₃]
  · filter_upwards [hs.eventually_left_inverse] with z hz' hg'
    have hu : Q (z.1,0) = z := by rw [← hg']; exact hz'
    exact congrArg Prod.snd hu

theorem center (m : ℕ) (hg : AnalyticAt ℝ g (a,0))
    (hz : coeff g m a = 0) (hn : coeff g (m+1) a ≠ 0) :
    ∃ b : E → ℝ, AnalyticAt ℝ b a ∧ b a = 0 ∧
      (∀ᶠ y in 𝓝 a, coeff (shifted b g) m y = 0) ∧
      (∀ᶠ y in 𝓝 a, coeff g m y = 0 → b y = 0) := by
  have h₀ : jet g m (a,0) = 0 := by rw [jet_eq_factorial hg,hz,mul_zero]
  have h₁ : normal (jet g m) (a,0) ≠ 0 := by
    change jet g (m+1) (a,0) ≠ 0
    rw [jet_eq_factorial hg]
    exact mul_ne_zero (by positivity) hn
  obtain ⟨b,hb,hz,hg',hu⟩ := solve (analytic_jet hg m) h₀ h₁
  have ht : Tendsto (fun y : E => (y,b y)) (𝓝 a) (𝓝 (a,0)) := by
    simpa only [hz,id_eq] using tendsto_id.prodMk_nhds hb.continuousAt.tendsto
  have hs : Tendsto (fun y : E => (y,(0:ℝ))) (𝓝 a) (𝓝 (a,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  refine ⟨b,hb,hz,?_,?_⟩
  · filter_upwards [hg',hb.eventually_analyticAt,ht.eventually hg.eventually_analyticAt]
      with y hy hb' hy'
    have he : AnalyticAt ℝ g (y,b y+0) := by rwa [add_zero]
    have hj := jet_shifted (z := (y,0)) he hb' m
    rw [jet_eq_factorial (analytic_shifted he hb'),add_zero,hy] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by positivity)
  · filter_upwards [hs.eventually hu,hs.eventually hg.eventually_analyticAt] with y hu' hy he
    exact hu' (by rw [jet_eq_factorial hy,he,mul_zero])

omit [FiniteDimensional ℝ E] in
theorem coeff_shifted (hg : AnalyticAt ℝ g (a,0)) (hb : AnalyticAt ℝ b a) (hz : b a = 0)
    (k : ℕ) : coeff (shifted b g) k a = coeff g k a := by
  have he : AnalyticAt ℝ g (a,b a+0) := by rwa [hz,add_zero]
  have h := jet_shifted (z := (a,0)) he hb k
  rw [jet_eq_factorial (analytic_shifted he hb),hz,add_zero,jet_eq_factorial hg] at h
  exact mul_left_cancel₀ (by positivity : (k.factorial:ℝ) ≠ 0) h

end UniqueCFT.Rigidity.Hadamard
end
