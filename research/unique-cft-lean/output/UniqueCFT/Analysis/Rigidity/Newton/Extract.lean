module

public import UniqueCFT.Analysis.Rigidity.Newton.Radial
public import UniqueCFT.Analysis.Rigidity.Newton.Directions

/-! A common transverse coordinate change and radial factor at
arbitrarily close parameters of the analytic support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric Hadamard
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Set E} {a : E} {v : E × Pair → ℝ}

theorem Sector.point_smul (i : Sector) (r u : ℝ) :
    i.point r u = r • i.point 1 u := by
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp [Sector.point,smul_eq_mul]

theorem Sector.point_analytic (i : Sector) (u : ℝ) :
    AnalyticAt ℝ (i.point 1) u := by
  change AnalyticAt ℝ (fun t => i.point 1 t) u
  rcases i with ⟨i,j⟩
  cases i <;> cases j <;> simp only [Sector.point,one_mul,ite_true,Bool.false_eq_true,ite_false] <;>
    first | exact analyticAt_const.prod analyticAt_id | exact analyticAt_id.prod analyticAt_const

def oriented (v : E × Pair → ℝ) (P : Pair ≃L[ℝ] Pair) (p : E × Pair) := v (p.1,P p.2)

def Sector.chart (i : Sector) (P : Pair ≃L[ℝ] Pair) (x : (E × ℝ) × ℝ) :=
  ((x.1.1,P (i.point 1 x.2)),x.1.2)

theorem Sector.chart_analytic (i : Sector) (P : Pair ≃L[ℝ] Pair) (x : (E × ℝ) × ℝ) :
    AnalyticAt ℝ (i.chart P) x := by
  have hf : AnalyticAt ℝ (fun y : (E × ℝ) × ℝ => y.1.1) x := analyticAt_fst.comp analyticAt_fst
  have hs : AnalyticAt ℝ (fun y : (E × ℝ) × ℝ => y.1.2) x := analyticAt_snd.comp analyticAt_fst
  have hP : AnalyticAt ℝ (fun y : (E × ℝ) × ℝ => P (i.point 1 y.2)) x :=
    ((P : Pair →L[ℝ] Pair).analyticAt _).comp (x := x)
      (f := fun y : (E × ℝ) × ℝ => i.point 1 y.2) ((i.point_analytic x.2).comp analyticAt_snd)
  exact (hf.prod hP).prod hs

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Sector.radial_eq (i : Sector) (P : Pair ≃L[ℝ] Pair) (x : (E × ℝ) × ℝ) :
    i.slice (oriented v P) x = radial v (i.chart P x) := by
  rw [Sector.slice,oriented,i.point_smul,map_smul]
  rfl

def Prepared (w : (E × ℝ) × ℝ → ℝ) (a : E) (n : ℕ) : Prop :=
  ∃ f : (E × ℝ) × ℝ → ℝ,
    (∀ u, AnalyticAt ℝ f ((a,0),u)) ∧ f ((a,0),-1) ≠ 0 ∧ f ((a,0),1) ≠ 0 ∧
    ∀ u, ∀ᶠ x in 𝓝 ((a,0),u), w x = x.1.2^n * f x

theorem extract (hv : AnalyticAt ℝ v (a,0)) (hd : Detects A a)
    (hz : ¬∀ᶠ x in 𝓝 (a,(0:Pair)), v x = 0) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ (P : Pair ≃L[ℝ] Pair) (n : ℕ), ∀ i : Sector,
      Prepared (i.slice (oriented v P)) y n := by
  obtain ⟨n,hs,he⟩ := radial_order hv hd hz
  have ha : ∀ᶠ y in 𝓝 a, AnalyticAt ℝ v (y,0) :=
    (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually hv.eventually_analyticAt
  apply (hs.and_eventually (ha.and (eventually_eventually_nhds.mpr he))).mono
  rintro y ⟨⟨hy,hh⟩,hv',hk⟩
  have hu (u : Pair) : AnalyticAt ℝ (fun w => coeff (radial v) n (y,w)) u :=
    (analytic_coeff (analytic_radial hv' u) n).comp (x := u) (f := fun w => (y,w))
      (analyticAt_const.prod analyticAt_id)
  obtain ⟨P,hP⟩ := directions hu hh
  refine ⟨hy,P,n,fun i =>
    ⟨tail (radial v) n ∘ i.chart P,?_,(hP i).1,(hP i).2,?_⟩⟩
  · intro u
    exact (analytic_tail (analytic_radial hv' (P (i.point 1 u))) n).comp
      (f := i.chart P) (x := ((y,0),u))
      (i.chart_analytic P ((y,0),u))
  intro u
  have ht : ∀ᶠ x in 𝓝 ((y,P (i.point 1 u)),(0:ℝ)),
      radial v x = x.2^n • tail (radial v) n x := by
    apply factor (analytic_radial hv' _)
    intro k hk'
    have hf : Tendsto Prod.fst (𝓝 (y,P (i.point 1 u))) (𝓝 y) := continuous_fst.tendsto _
    exact (hf.eventually hk).mono fun x hx => hx k hk' x.2
  filter_upwards [(i.chart_analytic P ((y,0),u)).continuousAt.eventually ht] with x hx
  rw [i.radial_eq]
  exact hx

end UniqueCFT.Rigidity.Newton
end
