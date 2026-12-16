module

public import UniqueCFT.Geometry.Sector.WingBoundary
public import UniqueCFT.Geometry.Pulse.ProjectedBarrier
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Every interior point has an open neighborhood captured by all sufficiently
late developments. The comparison with the limiting null edge only needs
a compact set of angles since the remote edge does not move. A continuous
barrier in the projected plane then traps the entire causal shadow.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge Pulse Set Filter
open scoped Topology

variable {R k : ℝ} {F : Profile} {z : Point}

private theorem edge_continuous (hR : 0 < R) (hF : Fits 1 1 0 F) (y : ℝ) :
    ContinuousAt (fun x : (ℝ × Point) × ℝ => turn R (rimPoint R x.1.1 F x.2))
      ((R⁻¹,z),y) := by
  have hc : Continuous (reach R F) :=
    continuous_const.div hF.continuous (fun t => (one_pos.trans_le (hF.lower t)).ne')
  have hn : 1+R⁻¹*(reach R F y - R) ≠ 0 := by
    rw [show 1+R⁻¹*(reach R F y - R) = reach R F y / R by field_simp; ring]
    exact (div_pos (reach_pos hR hF y) hR).ne'
  apply (continuous_turn R).continuousAt.comp
  unfold rimPoint
  fun_prop

theorem eventual_separation (hR : 0 < R) (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F)
    (hz : z ∈ sector ((2*R)⁻¹ • F) (2*R)) :
    ∀ᶠ x : ℝ × Point in 𝓝 (R⁻¹,z), x.2 ∈ sector ((2*R)⁻¹ • F) (2*R) ∧
      ∀ y : ℝ, spacelike x.2 (turn R (rimPoint R x.1 F y)) := by
  obtain ⟨_,M,_,hM⟩ := ht
  have hc : ∀ᶠ x : ℝ × Point in 𝓝 (R⁻¹,z),
      ∀ y ∈ Icc (-M) M, spacelike x.2 (turn R (rimPoint R x.1 F y)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro y _
    have ho : IsOpen {p : Point × Point | spacelike p.1 p.2} :=
      isOpen_lt continuous_const (by fun_prop)
    exact (((continuous_snd.comp continuous_fst).continuousAt.prodMk
      (edge_continuous (z := z) hR hF y))).eventually
        (ho.eventually_mem (rimPoint_spacelike hR hF hz.1 y))
  have hp : ∀ᶠ x : ℝ × Point in 𝓝 (R⁻¹,z), x.2 ∈ sector ((2*R)⁻¹ • F) (2*R) :=
    continuous_snd.continuousAt.eventually ((isOpen_sector _ _).eventually_mem hz)
  filter_upwards [hp,hc] with x hx hs
  refine ⟨hx,fun y => ?_⟩
  rcases le_total |y| M with hy|hy
  · exact hs y (abs_le.mp hy)
  rw [rimPoint_fixed R x.1 R⁻¹ hF (hM y (Or.inr (by simpa using hy)))]
  exact rimPoint_spacelike hR hF hx.1 y

theorem inner_of_separation (hR : 0 < R) (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F)
    {f : Slice}
    (hcl : ∀ q : Point, |q.2.2| ≤ R → 0 < R+q.2.2 →
      (R+q.2.2)*F (-q.2.1/(R+q.2.2)) ≤ 2*R → sheet R k q → q ∈ f.graph)
    (hneg : (-R,0,-R) ∈ f.graph)
    (hz : z ∈ sector ((2*R)⁻¹ • F) (2*R))
    (hs : ∀ y : ℝ, spacelike z (turn R (rimPoint R k F y))) :
    z ∈ turn R '' dev f (domain R F) := by
  obtain ⟨p,rfl⟩ := (turnEquiv R).surjective z
  change turn R p ∈ sector ((2*R)⁻¹ • F) (2*R) at hz
  refine ⟨p,fun q hq hn => (margin_pos hR hF).mp ?_,rfl⟩
  apply Slice.projected_barrier hq hn (continuous_margin R hF ht)
    ((margin_pos hR hF).mpr (domain_of_cone hR hF hz.1))
  intro v hv
  rcases margin_zero hR hF hv with rfl|⟨y,rfl⟩
  · exact ⟨_,hneg,rfl,(turn_spacelike R _ _).mp (tip_spacelike hz)⟩
  exact ⟨_,rimPoint_graph hR hF hcl y,rfl,(turn_spacelike R _ _).mp (hs y)⟩

theorem inner_shadow (hR : 0 < R) (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F)
    {k : ℕ → ℝ} (hk : Tendsto k atTop (𝓝 R⁻¹)) {f : ℕ → Slice}
    (hcl : ∀ j, ∀ q : Point, |q.2.2| ≤ R → 0 < R+q.2.2 →
      (R+q.2.2)*F (-q.2.1/(R+q.2.2)) ≤ 2*R → sheet R (k j) q → q ∈ (f j).graph)
    (hneg : ∀ j, (-R,0,-R) ∈ (f j).graph)
    (hz : z ∈ sector ((2*R)⁻¹ • F) (2*R)) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∀ᶠ j in atTop, U ⊆ turn R '' dev (f j) (domain R F) := by
  obtain ⟨A,U,ha,hr,hu,hz',hs⟩ := mem_nhds_prod_iff'.mp
    (eventual_separation hR hF ht hz)
  refine ⟨U,hu,hz',?_⟩
  filter_upwards [hk (ha.mem_nhds hr)] with j hj p hp
  obtain ⟨h₁,h₂⟩ := hs (show (k j,p) ∈ A ×ˢ U from ⟨hj,hp⟩)
  exact inner_of_separation hR hF ht (hcl j) (hneg j) h₁ h₂

end UniqueCFT.Geometry.Sector.Wing
end
