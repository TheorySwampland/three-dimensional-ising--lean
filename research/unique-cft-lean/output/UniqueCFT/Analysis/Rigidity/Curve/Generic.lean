module

public import UniqueCFT.Analysis.Rigidity.Curve.Select
public import UniqueCFT.Analysis.Rigidity.Axis
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology

/-! A simultaneous regular direction for a finite analytic family.
If a member vanishes along the line, it already vanishes as a germ.
The direction can be chosen away from two prescribed hyperplanes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Curve

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] {p : ι → E → ℝ} {f : E → ℝ}

def OnLine (f : E → ℝ) (v : E) : Prop :=
  (∀ᶠ x in 𝓝 (0:E), f x = 0) ∨ ¬∀ᶠ t in 𝓝 (0:ℝ), f (t • v) = 0

omit [NormedSpace ℝ E] in
private theorem frequent_meet {P Q : E → Prop} (h : ∃ᶠ x in 𝓝 (0:E), P x)
    (ho : ∀ᶠ x in 𝓝 (0:E), P x → ∀ᶠ y in 𝓝 x, P y)
    (hd : ∀ᶠ x in 𝓝 (0:E), ∃ᶠ y in 𝓝 x, Q y) :
    ∃ᶠ x in 𝓝 (0:E), P x ∧ Q x := by
  rw [frequently_iff_forall_eventually_exists_and]
  intro R hR
  obtain ⟨x,hx,hs,ht,hr⟩ := (h.and_eventually
    (ho.and (hd.and (eventually_eventually_nhds.mpr hR)))).exists
  obtain ⟨y,hy,hy',hy''⟩ := (ht.and_eventually ((hs hx).and hr)).exists
  exact ⟨y,⟨hy',hy⟩,hy''⟩

private theorem dense_good (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ x in 𝓝 (0:E), ∃ᶠ y in 𝓝 x, (∀ᶠ z in 𝓝 (0:E), f z = 0) ∨ f y ≠ 0 := by
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  have ha : AnalyticOnNhd ℝ f (ball 0 r) := hu
  filter_upwards [ball_mem_nhds (0:E) hr] with x hx
  by_cases h : ∀ᶠ z in 𝓝 (0:E), f z = 0
  · exact (Eventually.of_forall fun _ => Or.inl h).frequently
  by_contra! he
  have he' : f =ᶠ[𝓝 x] fun _ => 0 := he.mono fun _ hy => hy.2
  have ht := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected hx he'
  exact h ((show ∀ᶠ z in 𝓝 (0:E), z ∈ ball (0:E) r from ball_mem_nhds _ hr).mono fun _ hy => ht hy)

private theorem line_good (hf : AnalyticAt ℝ f 0) :
    ∀ᶠ y in 𝓝 (0:E), ((∀ᶠ z in 𝓝 (0:E), f z = 0) ∨ f y ≠ 0) → OnLine f y := by
  obtain ⟨r,hr,hu⟩ := Metric.eventually_nhds_iff_ball.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds (0:E) hr] with y hy hh
  refine hh.imp_right fun hn hz => hn ?_
  have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • y)) (Icc 0 1) := by
    intro t ht
    have hm : t • y ∈ ball (0:E) r := by
      rw [mem_ball,dist_zero_right] at hy ⊢
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hy
    exact (hu _ hm).comp (x := t) (f := fun s : ℝ => s • y) (analyticAt_id.smul analyticAt_const)
  have he := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_Icc
    (left_mem_Icc.mpr zero_le_one) hz (right_mem_Icc.mpr zero_le_one)
  simpa only [one_smul] using he

private theorem regular_lines (hp : ∀ i, AnalyticAt ℝ (p i) 0) :
    ∃ᶠ v in 𝓝 (0:E), ∀ i, OnLine (p i) v := by
  classical
  let G (i : ι) (v : E) := (∀ᶠ z in 𝓝 (0:E), p i z = 0) ∨ p i v ≠ 0
  have hh (s : Finset ι) : ∃ᶠ v in 𝓝 (0:E), ∀ i ∈ s, G i v := by
    induction s using Finset.induction_on with
    | empty => exact (Eventually.of_forall fun _ => by simp).frequently
    | @insert i s _ ih =>
      have ho : ∀ᶠ v in 𝓝 (0:E), (∀ j ∈ s, G j v) → ∀ᶠ y in 𝓝 v, ∀ j ∈ s, G j y := by
        filter_upwards [eventually_all.mpr fun j => (hp j).eventually_analyticAt] with v hv h
        apply (eventually_all_finset _).mpr
        intro j hj
        rcases h j hj with he|he
        · exact .of_forall fun _ => Or.inl he
        exact ((hv j).continuousAt.eventually_ne he).mono fun _ hy => Or.inr hy
      apply (frequent_meet ih ho (dense_good (hp i))).mono
      intro v hv j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact hv.2
      exact hv.1 j h
  exact ((hh Finset.univ).and_eventually (eventually_all.mpr fun i => line_good (hp i))).mono
    fun _ h i => h.2 i (h.1 i (Finset.mem_univ _))

theorem OnLine.scale {v : E} (h : OnLine f v) {c : ℝ} (hc : c ≠ 0) : OnLine f (c • v) := by
  refine h.imp_right fun hn hz => hn ?_
  have ht : Tendsto (fun t : ℝ => t/c) (𝓝 0) (𝓝 0) := by
    simpa only [zero_div] using (continuous_id'.div_const c).tendsto 0
  filter_upwards [ht.eventually hz] with t he
  rwa [smul_smul,div_mul_cancel₀ _ hc] at he

theorem choose_direction (hp : ∀ i, AnalyticAt ℝ (p i) 0)
    {R D : E →L[ℝ] ℝ} (hR : ∃ x, R x ≠ 0) (hD : ∃ x, D x ≠ 0) :
    ∃ v : E, R v = 1 ∧ D v ≠ 0 ∧ ∀ i, OnLine (p i) v := by
  let q : Option (Option ι) → E → ℝ := fun i => i.elim R fun j => j.elim D p
  have hq : ∀ i, AnalyticAt ℝ (q i) 0 := by
    rintro (_|(_|i))
    · exact R.analyticAt _
    · exact D.analyticAt _
    exact hp i
  obtain ⟨u,hu⟩ := (regular_lines hq).exists
  have hne (T : E →L[ℝ] ℝ) (ht : ∃ x, T x ≠ 0) (h : OnLine (fun x => T x) u) : T u ≠ 0 := by
    rcases h with h|h
    · obtain ⟨x,hx⟩ := ht
      have hh : AnalyticOnNhd ℝ T univ := fun _ _ => T.analyticAt _
      exact (hx (hh.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
        (convex_univ (𝕜 := ℝ)).isPreconnected (mem_univ 0) h (mem_univ x))).elim
    exact fun he => h (.of_forall fun t => by simp only [map_smul,he,smul_zero])
  have hr := hne R hR (hu none)
  have hd := hne D hD (hu (some none))
  exact ⟨(R u)⁻¹ • u,by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hr],
    by rw [map_smul,smul_eq_mul]; exact mul_ne_zero (inv_ne_zero hr) hd,
    fun i => (hu (some (some i))).scale (inv_ne_zero hr)⟩

end UniqueCFT.Rigidity.Curve
end
