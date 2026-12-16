module

public import UniqueCFT.Analysis.Rigidity.Hadamard
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity

/-! The first nonzero normal power near a set of parameters which
detects analytic identities. The analytic factorization holds on a
whole neighborhood, rather than only on the observed parameters. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Filter Set Metric
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E × ℝ → F} {a : E}

/-- Near this base point every local analytic relation on the
parameter set is an identity of germs. -/
def Detects (A : Set E) (a : E) : Prop :=
  ∀ g : E → ℝ, AnalyticAt ℝ g a →
    (∀ᶠ y in 𝓝 a, y ∈ A → g y = 0) → ∀ᶠ y in 𝓝 a, g y = 0

namespace Hadamard

def tail (f : E × ℝ → F) : ℕ → E × ℝ → F
  | 0 => f
  | n+1 => quotient (tail f n)

def coeff (f : E × ℝ → F) (n : ℕ) (y : E) := tail f n (y,0)

theorem analytic_tail (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    AnalyticAt ℝ (tail f n) (a,0) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact analytic_quotient ih

theorem analytic_coeff (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    AnalyticAt ℝ (coeff f n) a :=
  (analytic_tail hf n).comp (f := fun y => (y,0)) (x := a) (analyticAt_id.prod analyticAt_const)

theorem expansion (hf : AnalyticAt ℝ f (a,0)) (n : ℕ) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ)), f x = (∑ j ∈ Finset.range n, x.2^j • coeff f j x.1) +
      x.2^n • tail f n x := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    filter_upwards [ih,expand (analytic_tail hf n)] with x hx he
    rw [Finset.sum_range_succ,hx,he,smul_add,pow_succ,mul_smul,add_assoc]
    rfl

theorem factor (hf : AnalyticAt ℝ f (a,0)) {n : ℕ}
    (hz : ∀ j < n, ∀ᶠ y in 𝓝 a, coeff f j y = 0) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ)), f x = x.2^n • tail f n x := by
  have h₀ : ∀ᶠ y in 𝓝 a, ∀ j ∈ Finset.range n, coeff f j y = 0 :=
    (eventually_all_finset _).mpr fun j hj => hz j (Finset.mem_range.mp hj)
  have ht : Tendsto Prod.fst (𝓝 (a,(0:ℝ))) (𝓝 a) := continuous_fst.tendsto _
  filter_upwards [expansion hf n,ht.eventually h₀] with x hx he
  rw [hx,Finset.sum_eq_zero (fun i hi => by rw [he i hi,smul_zero]),zero_add]

theorem zero_line (hf : AnalyticAt ℝ f (a,0)) (hz : ∀ j, coeff f j a = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), f (a,t) = 0 := by
  have ht : Tendsto (fun t : ℝ => (a,t)) (𝓝 0) (𝓝 (a,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have h : AnalyticAt ℝ (fun t => f (a,t)) 0 :=
    hf.comp (f := fun t => (a,t)) (x := 0) (analyticAt_const.prod analyticAt_id)
  by_contra hn
  obtain ⟨n,g,hg,hg₀,he⟩ := h.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hn
  have hx : (fun t : ℝ => g t) =ᶠ[𝓝[≠] 0] (fun t => t • tail f (n+1) (a,t)) := by
    rw [eventuallyEq_iff_exists_mem]
    let U := {t : ℝ | f (a,t) = (t-0)^n • g t ∧
      f (a,t) = (∑ j ∈ Finset.range (n+1), t^j • coeff f j a) +
        t^(n+1) • tail f (n+1) (a,t)}
    have hu : U ∈ 𝓝 (0:ℝ) := he.and (ht.eventually (expansion hf (n+1)))
    refine ⟨U ∩ {0}ᶜ,inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin,?_⟩
    rintro t ⟨⟨h₁,h₂⟩,ht'⟩
    have h₀ : t ≠ 0 := ht'
    rw [sub_zero] at h₁
    simp only [hz,smul_zero,Finset.sum_const_zero,zero_add,pow_succ,mul_smul] at h₂
    exact (smul_right_inj (pow_ne_zero n h₀)).mp (h₁.symm.trans h₂)
  have hh : ContinuousAt (fun t : ℝ => t • tail f (n+1) (a,t)) 0 :=
    continuousAt_id.smul ((analytic_tail hf (n+1)).continuousAt.comp
      (f := fun t => (a,t)) (continuousAt_const.prodMk continuousAt_id))
  have hy := tendsto_nhds_unique
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    ((hh.tendsto.mono_left nhdsWithin_le_nhds).congr' hx.symm)
  exact hg₀ (hy.trans (zero_smul _ _))

theorem zero_germ (hf : AnalyticAt ℝ f (a,0))
    (hz : ∀ j, ∀ᶠ y in 𝓝 a, coeff f j y = 0) :
    ∀ᶠ x in 𝓝 (a,(0:ℝ)), f x = 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  rw [← ball_prod_same] at ha
  have h₀ : (0:ℝ) ∈ ball 0 r := mem_ball_self hr
  have hc (n : ℕ) : EqOn (coeff f n) (fun _ => 0) (ball a r) := by
    have ht : AnalyticOnNhd ℝ (coeff f n) (ball a r) :=
      fun y hy => analytic_coeff (ha (y,0) ⟨hy,h₀⟩) n
    exact ht.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected (mem_ball_self hr) (hz n)
  filter_upwards [ball_mem_nhds (a,(0:ℝ)) hr] with ⟨y,t⟩ h
  rw [← ball_prod_same] at h
  have hu : AnalyticOnNhd ℝ (fun s => f (y,s)) (ball (0:ℝ) r) := fun s hs =>
    (ha (y,s) ⟨h.1,hs⟩).comp (f := fun u => (y,u)) (x := s) (analyticAt_const.prod analyticAt_id)
  exact hu.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected h₀
    (zero_line (ha (y,0) ⟨h.1,h₀⟩) (fun n => hc n h.1)) h.2

end Hadamard

theorem Detects.factor {A : Set E} (h : Detects A a) {g : E × ℝ → ℝ}
    (hg : AnalyticAt ℝ g (a,0)) :
    (∀ᶠ x in 𝓝 (a,(0:ℝ)), g x = 0) ∨
    ∃ (n : ℕ) (u : E × ℝ → ℝ), AnalyticAt ℝ u (a,0) ∧
      (∀ᶠ x in 𝓝 (a,(0:ℝ)), g x = x.2^n*u x) ∧
      ∃ᶠ y in 𝓝 a, y ∈ A ∧ u (y,0) ≠ 0 := by
  classical
  let good (n : ℕ) := ∃ᶠ y in 𝓝 a, y ∈ A ∧ Hadamard.coeff g n y ≠ 0
  have he (n : ℕ) (hn : ¬good n) : ∀ᶠ y in 𝓝 a, Hadamard.coeff g n y = 0 := by
    apply h _ (Hadamard.analytic_coeff hg n)
    filter_upwards [not_frequently.mp hn] with y hy hy'
    exact not_ne_iff.mp fun h => hy ⟨hy',h⟩
  by_cases hx : ∃ n, good n
  · right
    refine ⟨Nat.find hx,Hadamard.tail g (Nat.find hx),Hadamard.analytic_tail hg _,?_,
      Nat.find_spec hx⟩
    exact Hadamard.factor hg (fun i hi => he _ (Nat.find_min hx hi))
  left
  exact Hadamard.zero_germ hg (fun n => he n (fun e => hx ⟨n,e⟩))

end UniqueCFT.Rigidity
end
