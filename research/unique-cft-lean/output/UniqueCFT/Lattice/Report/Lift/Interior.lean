module

public import UniqueCFT.Lattice.Report.Lift.Support
public import UniqueCFT.Lattice.Report.Lift.Width
public import UniqueCFT.Lattice.Report.Lift.Derivative
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The last update looks only at a strictly smaller magnetic ball.
Inactive sites of the finite letter array can be filled by fixed
coins before testing measurability in the smaller sigma algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D Coupling Response.Block
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {K : Kernel P.menu.A} {n : ℕ} {hn : 0 < n} {r : ℝ}

def after (P : Protocol ν p) (i : P.menu.I) (K : Kernel P.menu.A)
    (n : ℕ) (hn : 0 < n) (Δ α : ℝ) (X : TemperedField) :=
  (product K n (fine n hn Δ X)).bind ((P.menu.rule i).block n α P.menu.mark)

def Interior (P : Protocol ν p) (i : P.menu.I) (n : ℕ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < P.menu.radius i ∧
    ∀ j ∈ (P.menu.rule i).active n, ‖latticePoint (n:ℝ)⁻¹ j.val‖ + 1 / (2*n:ℝ) ≤ r

private theorem clear (P : Protocol ν p) (i : P.menu.I) (k : (P.menu.rule i).I) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Site, weight n ((P.menu.rule i).test k) j ≠ 0 →
      ‖latticePoint (n:ℝ)⁻¹ j‖ + 1/(2*n:ℝ) < P.menu.radius i := by
  let F := P.menu.rule i
  by_cases h : (tsupport ⇑(F.test k)).Nonempty
  · obtain ⟨x,hx,hmax⟩ := (F.interior k).1.isCompact.exists_isMaxOn h continuous_norm.continuousOn
    have hx' : ‖x‖ < P.menu.radius i := by
      simpa only [Metric.mem_ball,dist_zero_right] using (F.interior k).2 hx
    have ht : Tendsto (fun n : ℕ => (1:ℝ)/(2*n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<2))
    filter_upwards [ht.eventually_lt_const (sub_pos.mpr hx')] with n hn j hj
    exact (add_lt_add_of_le_of_lt (hmax (subset_tsupport _ hj)) hn).trans_eq (by ring)
  exact .of_forall fun n j hj => (h ⟨latticePoint (n:ℝ)⁻¹ j,subset_tsupport _ hj⟩).elim

theorem eventually_interior (P : Protocol ν p) :
    ∀ᶠ n : ℕ in atTop, ∀ i, Interior P i n := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_all.mpr (clear P i)] with n hc
  let S := (P.menu.rule i).active n
  let f (j : Index n) := ‖latticePoint (n:ℝ)⁻¹ j.val‖ + 1/(2*n:ℝ)
  have hp := P.radius_pos i
  by_cases hs : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := S.exists_max_image f hs
    obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨max (f j) (P.menu.radius i/2),(half_pos hp).trans_le (le_max_right _ _),
      max_lt (hc k _ hk) (half_lt_self hp),
      fun l hl => (hmax l hl).trans (le_max_left _ _)⟩
  exact ⟨_,half_pos hp,half_lt_self hp,fun j hj => (hs ⟨j,hj⟩).elim⟩

private theorem pull_test (hn : 0 < n) (j : Index n)
    (hc : ‖latticePoint (n:ℝ)⁻¹ j.val‖ + 1 / (2*n:ℝ) ≤ r)
    (Δ : ℝ) :
    @Measurable TemperedField TemperedField (localField (Metric.ball 0 r))
      (localField (Metric.ball 0 (1/2))) (fineShift n hn Δ j) := by
  let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 r)
  apply measurable_localField
  intro f hf hV
  let v := latticePoint 1 j.val
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let e : Point 2 ≃ₜ Point 2 :=
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (n:ℝ) hp.ne') :
      Point 2 ≃L[ℝ] Point 2).toHomeomorph).trans (Homeomorph.subRight v)
  let g := dilateTest n hp (f.compSubConstCLM ℝ v)
  have hg : HasCompactSupport ⇑g := hf.comp_homeomorph e
  have hu : tsupport ⇑g ⊆ Metric.ball 0 r := by
    change tsupport (⇑f ∘ ⇑e) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro x hx
    have hd : ‖(n:ℝ) • x-v‖ < 1/2 := by
      simpa only [Metric.mem_ball,dist_zero_right] using! hV hx
    have hy : (n:ℝ)⁻¹ • v = latticePoint (n:ℝ)⁻¹ j.val := by
      ext k
      simp [v,latticePoint]
    have he : ‖x-latticePoint (n:ℝ)⁻¹ j.val‖ < 1 / (2*n:ℝ) := by
      rw [← hy,show x - (n:ℝ)⁻¹ • v = (n:ℝ)⁻¹ • ((n:ℝ) • x-v) by
        rw [smul_sub,inv_smul_smul₀ hp.ne'],norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le]
      exact (mul_lt_mul_of_pos_left hd (inv_pos.mpr hp)).trans_eq (by ring)
    rw [Metric.mem_ball,dist_zero_right]
    exact (norm_le_norm_sub_add x (latticePoint (n:ℝ)⁻¹ j.val)).trans_lt
      ((add_lt_add_left he _).trans_le (by rwa [add_comm]))
  exact measurable_const.mul (measurable_eval hg hu)

theorem Interior.support (h : Interior P i n) (hn : 0 < n) :
    ∃ r : ℝ, 0 < r ∧ r < P.menu.radius i ∧
      ∀ {K : Kernel P.menu.A}, Local K (P.menu.radius i) →
      ∀ Δ α, Local (after P i K n hn Δ α) r := by
  obtain ⟨R,hR,hR',hh⟩ := h
  refine ⟨R,hR,hR',?_⟩
  intro K hk Δ α b
  let _ : MeasurableSpace TemperedField := localField (Metric.ball 0 R)
  let F := P.menu.rule i
  let k (X : TemperedField) (j : Index n) :=
    if j ∈ F.active n then K (fineShift n hn Δ j X) else K 0
  have hm (j : Index n) (a : P.menu.A) : Measurable (fun X => (k X j).mass a) := by
    by_cases hj : j ∈ F.active n
    · simp only [k,ite_eq_left hj]
      exact ((hk.mono (P.radius_lt i).le) a).comp (pull_test hn j (hh j hj) Δ)
    simp only [k,ite_eq_right hj]
    exact measurable_const
  have he : (fun X => (after P i K n hn Δ α X).mass b) =
      fun X => (Law.array (k X)).mean (fun x => (F.block n α P.menu.mark x).mass b) := by
    funext X
    exact Law.array_local (F.reads n α P.menu.mark b) (fun j hj => (ite_eq_left hj).symm)
  rw [he]
  exact Finset.measurable_sum _ fun x _ =>
    (Finset.measurable_prod _ fun j _ => hm j (x j)).mul measurable_const

end UniqueCFT.Report.Lift
end
