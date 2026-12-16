module

public import UniqueCFT.Analysis.Rigidity.Newton.Energy
public import UniqueCFT.Analysis.Rigidity.SupportRank
public import UniqueCFT.Analysis.Rigidity.DetectParameter
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-! Two transverse coordinates on a least analytic support.
The ambient dimension and the tangential dimension are unrestricted.
We contract in the transverse coordinates and then return through the
same analytic chart that straightened the support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.AnalyticSupport

open Filter Set Metric Newton
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {A : Set E} {p : AnalyticSupport A} {f : E → E}

theorem exists_normal_pair
    (hd : Module.finrank ℝ E = Module.finrank ℝ p.plane + 2) :
    ∃ L : (p.plane × Pair) ≃L[ℝ] E, ∀ y : p.plane, L (y,0) = y := by
  obtain ⟨W,hW⟩ := Submodule.exists_isCompl p.plane
  have he : Module.finrank ℝ Pair = Module.finrank ℝ W := by
    have h := Submodule.finrank_add_eq_of_isCompl hW
    change Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ W
    rw [Module.finrank_prod,Module.finrank_self]
    omega
  let P := ContinuousLinearEquiv.ofFinrankEq he
  let Q := (p.plane.prodEquivOfIsCompl W hW).toContinuousLinearEquiv
  refine ⟨((ContinuousLinearEquiv.refl ℝ p.plane).prodCongr P).trans Q,?_⟩
  intro y
  change (y:E) + (P 0 : W).val = y
  rw [map_zero,Submodule.coe_zero,add_zero]

theorem Least.pair (hp : p.Least) (e : Engine p.plane) (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0)
    (hd : Module.finrank ℝ E = Module.finrank ℝ p.plane + 2) :
    ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖) := by
  obtain ⟨L,hL⟩ := exists_normal_pair hd
  let g := f ∘ p.lift
  have hg : AnalyticAt ℝ g 0 := hf.comp_of_eq p.analytic_lift p.lift_zero
  have he : ∀ᶠ x in 𝓝 p.point, x ∈ A → g (p.read x) = 0 := by
    filter_upwards [hz,p.lift_read] with x hx hx' hm
    exact (by rw [show g (p.read x) = f (p.lift (p.read x)) by rfl,hx',hx hm])
  have ht : Tendsto p.plane.subtypeL (𝓝 0) (𝓝 0) := by
    simpa only [map_zero] using p.plane.subtypeL.continuous.tendsto 0
  have hl : Tendsto (fun y : p.plane => p.lift y) (𝓝 0) (𝓝 p.point) := by
    simpa only [p.lift_zero] using! p.analytic_lift.continuousAt.tendsto.comp ht
  have h₀ : ∀ᶠ y in 𝓝 (0:p.plane), g (L (y,0)) = 0 := by
    filter_upwards [ht.eventually (hp.propagate hg he)] with y hy
    rw [hL]
    exact hy y.property
  have ha : AnalyticAt ℝ (g ∘ L) ((0:p.plane),0) :=
    hg.comp_of_eq ((L : p.plane × Pair →L[ℝ] E).analyticAt _) (map_zero L)
  have hc := e.norm_near p.parameter_zero hp.detects_near ha h₀
  rw [frequently_iff_forall_eventually_exists_and]
  intro Q hQ
  obtain ⟨y,⟨hy,hc'⟩,hr,hs,hq⟩ := (hc.and_eventually
    ((ht.eventually p.read_lift).and (hl.eventually (p.straightens.and hQ)))).exists
  refine ⟨p.lift y,⟨hy,?_⟩,hq⟩
  apply LocalContraction.transport (F := p.shifted (p.lift y)) _
    (fun _ => norm_nonneg _) hs
  apply equiv_image L (fun _ => norm_nonneg _)
  have hm (z : p.plane × Pair) : L (y+z.1,z.2) = (y:E) + L z := by
    rw [show (y+z.1,z.2) = (y,(0:Pair))+z from Prod.ext rfl (zero_add z.2).symm, map_add,hL]
  change p.read (p.lift (y:E)) = (y:E) at hr
  simpa only [Function.comp_def,g,hm,shifted,hr,add_sub_cancel] using hc'

theorem Least.low_pair (hp : p.Least) (e : Engine p.plane) (hf : AnalyticAt ℝ f p.point)
    (hz : ∀ᶠ x in 𝓝 p.point, x ∈ A → f x = 0)
    (hd : Module.finrank ℝ E ≤ Module.finrank ℝ p.plane + 2) :
    ∃ᶠ x in 𝓝 p.point, x ∈ A ∧ LocalContraction (fun z => ‖f (x+z)‖) := by
  rcases hd.eq_or_lt with he|he
  · exact hp.pair e hf hz he
  exact hp.low_codimension hf hz (by omega)

theorem rank_three_of_engine (e : ∀ V : Submodule ℝ E, Engine V)
    (hA : A.Nonempty) (hf : ∀ x ∈ A, AnalyticAt ℝ f x)
    (hz : ∀ x ∈ A, f x = 0) (hd : Module.finrank ℝ E ≤ 3)
    (hne : ∀ x ∈ A, ∃ᶠ y in 𝓝 x, y ∈ A ∧ y ≠ x) :
    ∃ x ∈ A, LocalContraction (fun z => ‖f (x+z)‖) := by
  obtain ⟨p,hp⟩ := exists_least hA
  have hr := Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr
    (p.no_isolation (hne p.point p.mem)))
  rw [finrank_bot] at hr
  exact (hp.low_pair (e p.plane) (hf _ p.mem) (.of_forall hz) (by omega)).exists

end UniqueCFT.Rigidity.AnalyticSupport
end
