module

public import UniqueCFT.Analysis.Rigidity.Ward.Clear
public import UniqueCFT.Analysis.Rigidity.Ward.VelocityBound
public import UniqueCFT.Analysis.Rigidity.Profile.Remove
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Local uniformity for the removal of the remote cutoff. Only
values of the kernel, not its derivatives, need an estimate at
infinity. The marks and outer radius may vary along any filter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Filter
open Profile (Config Cutoff separation extend)
open scoped Topology

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ ζ : Position → ℝ} {r s ε : ℝ} {x : Config ι}
    {K : Kernel (Option ι) E V}
    {β : Type*} {l : Filter β} {X : β → Config ι} {S : β → ℝ}

def TailKernel (K : Kernel (Option ι) E V) : Prop :=
  ∀ (u : Option ι → E) (A : Set (Config ι)), IsCompact A → A ⊆ (separation ι).region →
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ y ∈ A, ∀ z, R < ‖z‖ →
      ‖K (extend y z) u‖ ≤ M / ‖z‖^(4+c)

omit [DecidableEq ι] [Nontrivial ι] in
theorem radius_grows (hS : Tendsto S l atTop) (hX : Tendsto X l (𝓝 x)) (r ε : ℝ) :
    ∀ᶠ i in l, ‖X i‖+r*ε ≤ S i := by
  filter_upwards [hX.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖)),
    hS.eventually (eventually_ge_atTop (‖x‖+1+r*ε))] with i hi hi'
  exact le_trans (add_le_add_left (le_of_lt hi) _) hi'

theorem integrand_remote (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (hS : Tendsto S l atTop) (hX : Tendsto X l (𝓝 x)) (w : E) (v : ι → E) :
    ∃ c M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ᶠ i in l, Continuous (integrand χ ε K w (X i) v) ∧
      ∀ z, S i < ‖z‖ → ‖integrand χ ε K w (X i) v z‖ ≤ M / ‖z‖^(4+c) := by
  obtain ⟨A,hA,ha,ha'⟩ := exists_compact_subset (clear_open _ _ _) hx
  have hu : A ⊆ (separation ι).region := by
    intro y hy
    have hh : (r+1)*ε < (separation ι).val y := ha' hy
    have hr := zero_lt_one.trans_le hχ.radius
    exact (show 0 < (r+1)*ε by positivity).trans hh
  obtain ⟨c,R,M,hc,hM,hm⟩ := ht (extendSlots v w) A hA hu
  refine ⟨c,M,hc,hM,?_⟩
  filter_upwards [hX.eventually (mem_interior_iff_mem_nhds.mp ha),radius_grows hS hX r ε,
    hS.eventually (eventually_ge_atTop R)] with i hi hi' hr
  refine ⟨(integrand_smooth hK hχ he (ha' hi) w v).continuous,fun z hz => ?_⟩
  rw [integrand,hχ.exterior_one he (hi'.trans_lt hz),one_smul]
  exact hm _ hi _ (hr.trans_lt hz)

theorem outer_limit (Y : Velocity) (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (hS : Tendsto S l atTop) (hX : Tendsto X l (𝓝 x)) (w : E) (v : ι → E) :
    Tendsto (fun i => ∫ z, outerTerm Y χ ζ ε (S i) K w (X i) v z) l (𝓝 0) := by
  obtain ⟨c,M,hc,hM,hm⟩ := integrand_remote hK ht hχ he hx hS hX w v
  obtain ⟨J,_,hj⟩ := hζ.outer_flux V hc
  have hu : Tendsto (fun i => J*Y.growth*M/(S i)^c) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hc).comp hS)
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hm,hS.eventually (eventually_ge_atTop 1)] with i hi hr
  exact (hj M _ _ _ _ hM Y.growth_nonneg (zero_lt_one.trans_le hr) hi.1 Y.field_continuous hi.2
    (fun z hz => Y.field_growth z (hr.trans hz.le))).2

theorem inside_limit [CompleteSpace V] (hK : RegularKernel K) (ht : TailKernel K)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε) (hx : x ∈ clear ι r ε)
    (hS : Tendsto S l atTop) (hX : Tendsto X l (𝓝 x)) (w : E) (v : ι → E) :
    Tendsto (fun i => insideIntegral χ ζ ε (S i) K w (X i) v -
      regulated χ ε K w (X i) v) l (𝓝 0) := by
  obtain ⟨c,M,hc,hM,hm⟩ := integrand_remote hK ht hχ he hx hS hX w v
  have hp : 0 < 1+c := by positivity
  obtain ⟨J,_,hj⟩ := hζ.remove V hp
  have hu : Tendsto (fun i => J*M/(S i)^(1+c)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hp).comp hS)
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [hm,hS.eventually (eventually_gt_atTop 0)] with i hi hr
  refine (hj M _ _ hM hr hi.1 ?_).2
  rw [show (3:ℝ)+(1+c) = 4+c by ring]
  exact hi.2

end UniqueCFT.Rigidity.Ward
end
