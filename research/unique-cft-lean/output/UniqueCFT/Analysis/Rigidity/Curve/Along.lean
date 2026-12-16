module

public import UniqueCFT.Analysis.Rigidity.Curve.AnalyticPoly
public import UniqueCFT.Analysis.Rigidity.Curve.Lift
public import UniqueCFT.Analysis.Rigidity.Curve.Select
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Lift a projected curve through a polynomial equation. The
additional width test ensures every witness is in a fixed compact
interval once the base parameter is sufficiently small. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Set Filter Polynomial SignType
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {p : ι → E → ℝ[X]} {k : ι → SignType}
    {F : E → ℝ[X]} {γ : ℝ → E} {L : E →L[ℝ] ℝ}

theorem AnalyticPoly.along (hF : AnalyticPoly F)
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (u : ℝ) :
    AnalyticAt ℝ (fun x : ℝ × ℝ => (F (γ x.1)).eval x.2) (0,u) := by
  obtain ⟨n,hn⟩ := hF.bound
  have he (x : ℝ × ℝ) := eval_eq_sum_range' (Nat.lt_succ_of_le (hn (γ x.1))) x.2
  simp only [he]
  apply Finset.analyticAt_fun_sum
  intro j _
  have h := (hF.analytic j).comp_of_eq hγ h₀
  exact (h.comp (x := ((0:ℝ),u)) (f := Prod.fst) analyticAt_fst).mul (analyticAt_snd.pow j)

theorem guard_iff (L : E →L[ℝ] ℝ) (x : E) (u : ℝ) :
    sign ((X^2-C ((L x)^2)).eval u) = -1 ↔ |u| < |L x| := by
  rw [sign_eq_neg_one_iff,eval_sub,eval_pow,eval_X,eval_C,sub_neg,sq_lt_sq]

theorem lift_along (hp : ∀ i, AnalyticPoly (p i)) (hF : AnalyticPoly F)
    (hguard : ∃ i, k i = -1 ∧ ∀ y, p i y = X^2-C ((L y)^2))
    (hz : ∀ t, (F 0).eval t = 0 → t = 0)
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u, (F (γ t)).eval u = 0 ∧
      ∀ i, sign ((p i (γ t)).eval u) = k i) :
    ∃ δ : ℝ → E × ℝ, AnalyticAt ℝ δ 0 ∧ δ 0 = 0 ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, sign ((p i (δ t).1).eval (δ t).2) = k i := by
  have ht : Tendsto (fun t => |L (γ t)|) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_apply,h₀,map_zero,abs_zero] using
      (L.continuous.continuousAt.comp hγ.continuousAt).abs.tendsto
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ u ∈ Icc (-1:ℝ) 1,
      (F (γ t)).eval u = 0 ∧ ∀ i, sign ((p i (γ t)).eval u) = k i := by
    obtain ⟨i,hi,he⟩ := hguard
    filter_upwards [h,(ht.eventually_le_const one_pos).filter_mono nhdsWithin_le_nhds] with t hu ht'
    obtain ⟨u,hf,hp'⟩ := hu
    have h' := hp' i
    rw [hi,he,guard_iff] at h'
    exact ⟨u,abs_le.mp (h'.le.trans ht'),hf,hp'⟩
  obtain ⟨d,hd,b,hb,hb₀,he⟩ := lift (fun x => (F (γ x.1)).eval x.2)
    (fun i x => (p i (γ x.1)).eval x.2) k (hF.along hγ h₀)
    (fun i => (hp i).along hγ h₀) (by simpa only [h₀] using hz) hh
  exact ⟨fun t => (γ (t^d),b t),
    (hγ.comp_of_eq (analyticAt_id.pow d) (zero_pow hd.ne')).prod hb,
    by simp [zero_pow hd.ne',h₀,hb₀],he⟩

end UniqueCFT.Rigidity.Curve
end
