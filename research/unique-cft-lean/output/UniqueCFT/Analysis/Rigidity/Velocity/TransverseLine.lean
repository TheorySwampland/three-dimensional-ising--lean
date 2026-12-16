module

public import UniqueCFT.Analysis.Rigidity.Velocity.TransverseRoot
public import UniqueCFT.Analysis.Rigidity.Curve.Monic
public import UniqueCFT.Analysis.Rigidity.ParameterJet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Along each line parallel to a regular direction of an analytic
germ, finitely many real locations cover the small-height sites.
Both the number of locations and the allowed radius are uniform in
the base point. The locations may vary across lines. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Transverse

open Set Filter Metric Polynomial RealPreparation Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f u : E × ℝ → ℝ} {p : E → ℝ[X]} {x : E} {t a : ℝ}

private theorem product_line (hf : AnalyticAt ℝ f (x,t))
    (hu : AnalyticAt ℝ u (x,t))
    (he : ∀ᶠ z in 𝓝 (x,t), f z = u z * (p z.1).eval z.2) :
    normal f (x,t) = normal u (x,t) * (p x).eval t +
      u (x,t) * (p x).derivative.eval t := by
  have hh : (fun s : ℝ => f (x,s)) =ᶠ[𝓝 t] fun s => u (x,s) * (p x).eval s :=
    (continuousAt_const.prodMk_nhds continuousAt_id).eventually he
  exact (vertical hf).unique
    (((vertical hu).mul ((p x).hasDerivAt t)).congr_of_eventuallyEq hh)

private theorem unit_small (hu : AnalyticAt ℝ u (0,0)) (hne : u (0,0) ≠ 0) :
    ∃ r > (0:ℝ), ∀ᶠ z in 𝓝 ((0:E),(0:ℝ)), r * |normal u z| ≤ |u z| := by
  let r := |u (0,0)|/(|normal u (0,0)|+1)
  have hr : 0 < r := div_pos (abs_pos.mpr hne) (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos)
  have he : r * |normal u (0,0)| < |u (0,0)| := by
    refine (mul_lt_mul_of_pos_left (lt_add_one _) hr).trans_eq ?_
    exact div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos).ne'
  refine ⟨r,hr,?_⟩
  exact ((continuousAt_const.mul (analytic_normal hu).continuousAt.abs).eventually_lt
    hu.continuousAt.abs he).mono fun _ h => h.le

private theorem product_size {A B P Q m : ℝ} (ha : 0 ≤ a)
    (h : a*|B| ≤ |A|) (hq : a*|Q| ≤ m*|P|) :
    a*|B*P+A*Q| ≤ (m+1)*|A*P| := by
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha).trans ?_
  rw [abs_mul,abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_right h (abs_nonneg P),
    mul_le_mul_of_nonneg_left hq (abs_nonneg A)]

variable [FiniteDimensional ℝ E]

theorem lines (hf : AnalyticAt ℝ f (0,0)) (hn : ¬∀ᶠ t in 𝓝 (0:ℝ), f (0,t) = 0) :
    ∃ m : ℕ, ∃ r > (0:ℝ), ∀ x ∈ ball (0:E) r, ∃ b : Fin m → ℝ,
      ∀ t ∈ ball (0:ℝ) r, ∀ a ∈ Icc (0:ℝ) r, (∀ i, a ≤ |t-b i|) →
        a * |normal f (x,t)| ≤ ((m:ℝ)+1) * |f (x,t)| := by
  obtain ⟨p,hp,u,hu,hne,he⟩ := Curve.monic_prepare hf hn
  obtain ⟨m,hm⟩ := hp.degree
  obtain ⟨r,hr,h⟩ := unit_small hu hne
  obtain ⟨s,hs,hh⟩ := eventually_nhds_iff_ball.mp (h.and
    (hf.eventually_analyticAt.and (hu.eventually_analyticAt.and
      (eventually_eventually_nhds.mpr he))))
  refine ⟨m,min r s,lt_min hr hs,fun x hx => ?_⟩
  obtain ⟨z,hz⟩ : ∃ z : Fin m → ℂ, RootList (p x) z := by
    rw [← hm x]
    exact roots_exist (hp.monic x)
  refine ⟨fun i => (z i).re,fun t ht a ha hb => ?_⟩
  have hx' := (mem_ball.mp hx).trans_le (min_le_right _ _)
  have ht' := (mem_ball.mp ht).trans_le (min_le_right _ _)
  obtain ⟨h₀,hf',hu',he'⟩ := hh (x,t) (mem_ball.mpr (max_lt hx' ht'))
  rw [product_line hf' hu' he',he'.self_of_nhds]
  exact product_size ha.1 ((mul_le_mul_of_nonneg_right
    (ha.2.trans (min_le_left _ _)) (abs_nonneg _)).trans h₀) (hz.derivative_bound ha.1 hb)

end UniqueCFT.Rigidity.Velocity.Transverse
end
