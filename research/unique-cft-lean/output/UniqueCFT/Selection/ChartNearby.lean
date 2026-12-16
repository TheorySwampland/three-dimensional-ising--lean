module

public import UniqueCFT.Selection.ChartGerm
public import UniqueCFT.Selection.ChartBranch
public import UniqueCFT.Analysis.Rigidity.NearCenter
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Translated center potentials still control the full dynamics,
uniformly over fixed points near the base of one splitting. The
contraction constants are chosen before the new basepoint, while the
exponent and potential may vary with it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T U : E → E} {D : Set E} {q : E} {a L : ℝ} (M : Germ T q) (g : Gauge M.split)

def shifted (p : E) := fun z => M.drift (M.coordinate p + z)

def translated (p : E) (H : Center (M.shifted p)) (y : E) : SplitState where
  drift := M.f y
  stable := M.s g y
  unstable := M.u g y
  potential := H.H (M.coordinate y - M.coordinate p)
  drift_nonneg := norm_nonneg _
  stable_nonneg := g.nonneg _
  unstable_nonneg := g.nonneg _

omit [CompleteSpace E] in
theorem centered (p : E) :
    Tendsto (fun y => M.coordinate y - M.coordinate p) (𝓝 p) (𝓝 0) := by
  have h : Continuous M.coordinate := M.project.continuous.comp
    (continuous_id.sub continuous_const)
  simpa only [sub_self] using (h.tendsto p).sub_const (M.coordinate p)

theorem shifted_at (p y : E) : M.shifted p (M.coordinate y - M.coordinate p) =
    M.drift (M.coordinate y) := by
  rw [shifted,add_sub_cancel]

theorem translated_slope (p : E) (H : Center (M.shifted p)) (hb : H.b = 1) :
    ∀ᶠ y in 𝓝 p, |(M.translated g p H y).potential| ^ H.p ≤ M.f y := by
  filter_upwards [(M.centered p).eventually H.slope] with y hy
  rw [M.shifted_at,hb,one_mul] at hy
  exact hy

theorem translated_gain (p : E) (hp : T p = p) (hc : ContinuousAt T p)
    (H : Center (M.shifted p)) :
    ∀ᶠ y in 𝓝 p,
      H.a * M.f y ^ 2 - H.L *
        ‖M.coordinate (T y)-M.coordinate y-M.drift (M.coordinate y)‖^2 ≤
        (M.translated g p H (T y)).potential - (M.translated g p H y).potential := by
  have ht : Tendsto T (𝓝 p) (𝓝 p) := by simpa only [hp] using hc.tendsto
  have hu := (M.centered p).prodMk_nhds ((M.centered p).comp ht)
  filter_upwards [hu.eventually H.gain] with y hy
  simp only [Function.comp_apply,M.shifted_at,sub_sub_sub_cancel_right] at hy
  exact hy

theorem near_energy (ha : 0 < a) (hL : 0 < L)
    (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y) :
    ∀ᶠ p in 𝓝 q, T p = p → ∀ H : Center (M.shifted p), H.a = a → H.b = 1 → H.L = L →
      EnergyAt D U p := by
  obtain ⟨g⟩ := Gauge.exists_gauge M.split
  let κ := min g.gap a
  let B := M.K g
  let ε := κ / 6 / (1 + 6 * B)
  let δ := min 1 (ε/L)
  have hk : 0 < κ := lt_min g.pos ha
  have hB : 3 ≤ B := M.K_large g
  have hB' : 0 < B := lt_of_lt_of_le (by norm_num) hB
  have he : 0 < ε := by unfold ε; positivity
  have hd : 0 < δ := lt_min zero_lt_one (div_pos he hL)
  have hδ : L * δ^2 ≤ ε := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le
      (show δ ≤ 1 from min_le_left _ _)) hL.le).trans
      ((le_div_iff₀' hL).mp (min_le_right _ _))
  obtain ⟨_,V,hV,hv⟩ := M.derivative.exists_lipschitzOnWith
  filter_upwards [eventually_eventually_nhds.mpr hV,eventually_eventually_nhds.mpr hu,
    eventually_eventually_nhds.mpr (M.contracting g he),
    eventually_eventually_nhds.mpr (M.center_bound g hd),
    eventually_eventually_nhds.mpr (M.growth g),eventually_eventually_nhds.mpr (M.speed g),
    eventually_eventually_nhds.mpr ((M.s_limit g).eventually_le_const zero_lt_one),
    eventually_eventually_nhds.mpr ((M.u_limit g).eventually_le_const zero_lt_one),
    eventually_eventually_nhds.mpr (M.f_limit.eventually_lt_const zero_lt_one)]
    with p hVp hu' hco hce hgr hsp hs hu'' hf hp H hHa hHb hHL
  have hc : ContinuousAt T p := hv.continuousOn.continuousAt hVp
  let d : SplitControl :=
    ⟨H.p,κ,B,ε,H.half,H.lt_one,hk,(min_le_left _ _).trans g.small,
      (by linarith only [hB]),he.le,(mul_div_cancel₀ _ (by positivity : (1+6*B) ≠ 0)).le⟩
  let z := M.translated g p H
  have h₁ := M.translated_slope g p H hHb
  have hl : ∀ᶠ y in 𝓝 p, d.Local (z y) := by
    filter_upwards [hs,hu'',h₁] with y h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃.trans ((M.f_le g y).trans (le_mul_of_one_le_left
      (M.nonneg g y) d.growth))⟩
  have ht : Tendsto T (𝓝 p) (𝓝 p) := by simpa only [hp] using hc.tendsto
  refine ⟨d.power,fun y => (z y).energy,3,?_⟩
  filter_upwards [hl,ht.eventually hl,h₁,hf,M.translated_gain g p hp hc H,
    hu',hco,hce,hgr,hsp] with y h h' hsl hf' hg heq htr hcr hgr' hsp'
  constructor
  · have hpot : |(z y).potential| ≤ 1 := by
      by_contra! hbad
      exact (hsl.trans_lt hf').not_ge (Real.one_le_rpow hbad.le d.p_nonneg)
    have hss := pow_le_one₀ (z y).stable_nonneg h.stable (n := 2)
    have huu := pow_le_one₀ (z y).unstable_nonneg h.unstable (n := 2)
    rw [SplitState.energy,abs_le]
    constructor <;> linarith only [(abs_le.mp hpot).1,(abs_le.mp hpot).2,hss,huu,
      sq_nonneg (z y).stable,sq_nonneg (z y).unstable]
  intro hy
  rw [← heq hy]
  have hgain : κ * M.f y ^ 2 - ε * M.v g y ^ 2 ≤
      (z (T y)).potential - (z y).potential := by
    rw [hHa,hHL] at hg
    refine le_trans (sub_le_sub
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) ?_) hg
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcr 2) hL.le).trans
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hδ (sq_nonneg _)
  have hga : κ ≤ g.gap := min_le_left _ _
  have hstep : d.Advance (z y) (z (T y)) :=
    ⟨h,h',htr.1.trans (add_le_add
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hga _) (g.nonneg _)) le_rfl),
      htr.2.trans (add_le_add (mul_le_mul_of_nonneg_right
        (sub_le_sub_left hga _) (g.nonneg _)) le_rfl),hgain,hgr'⟩
  refine ⟨M.v g y,d.step hstep,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hsp'.trans (mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith only [hB]) (M.nonneg g y))

theorem near_contraction {G : M.Base → M.Base →L[ℝ] M.Base →L[ℝ] ℝ}
    (h : Relative G M.drift) (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y) :
    ∀ᶠ p in 𝓝 q, T p = p → LocalContraction (fun x => ‖M.shifted p x‖) → EnergyAt D U p := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  obtain ⟨_,ha,_,hL,hc⟩ := h.near_centers
  filter_upwards [M.near_energy ha hL hu,M.coordinate_limit.eventually hc,M.fixed_lift]
    with p hp hd hf hfix hcon
  obtain ⟨H,h₁,h₂,h₃⟩ := hd (hf hfix).1 hcon
  exact hp hfix H h₁ h₂ h₃

end UniqueCFT.Rigidity.Germ
end
