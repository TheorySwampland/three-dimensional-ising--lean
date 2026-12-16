module

public import UniqueCFT.Analysis.Rigidity.Chain.Speed
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Support numbers for admissible velocities. At each vertex choose
a maximizer for the incoming edge, using the closure of the allowed
set. The support inequality then handles the next edge regardless of
which maximizer was chosen. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def support (K : E → Set E) (x w : E) := ⨆ u : K x, ⟪w,u.val⟫

variable {K : E → Set E} {x u : E} {C : ℝ} {S : Set E} {F : E → ℝ}

theorem le_support (h : ∀ v ∈ K x, ‖v‖ ≤ C)
    (w : E) (hu : u ∈ closure (K x)) :
    ⟪w,u⟫ ≤ support K x w := by
  have hc : Continuous (fun v => ⟪w,v⟫) := continuous_const.inner continuous_id
  refine closure_minimal ?_ (isClosed_le hc continuous_const) hu
  intro v hv
  have hb : BddAbove (range (fun v : K x => ⟪w,v.val⟫)) := by
    refine ⟨‖w‖*C,?_⟩
    rintro _ ⟨y,rfl⟩
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (h _ y.property) (norm_nonneg _))
  exact le_ciSup hb ⟨v,hv⟩

variable [ProperSpace E]

theorem support_max (hx : (K x).Nonempty) (h : ∀ v ∈ K x, ‖v‖ ≤ C) (w : E) :
    ∃ u ∈ closure (K x), support K x w = ⟪w,u⟫ := by
  have hk : IsCompact (closure (K x)) := by
    refine (isCompact_closedBall (0:E) C).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_closedBall)
    intro v hv
    rw [mem_closedBall,dist_zero_right]
    exact h v hv
  obtain ⟨u,hu,hmax⟩ := hk.exists_isMaxOn (f := fun v => ⟪w,v⟫) hx.closure
    (continuous_const.inner continuous_id).continuousOn
  have : Nonempty (K x) := hx.to_subtype
  exact ⟨u,hu,le_antisymm (ciSup_le fun y : K x => hmax (subset_closure y.property))
    (le_support h w hu)⟩

theorem support_speed
    (h : ∀ x ∈ S, (K x).Nonempty ∧ ∀ u ∈ K x,
      ‖u‖ ≤ C*‖x‖ ∧ ⟪x,u⟫ ≥ ‖x‖^2/2 ∧ 0 ≤ fderiv ℝ F x u)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, ‖y-x‖^2/2 ≤ support K y (y-x) - support K x (y-x)) :
    Chain.Speed S F C := by
  intro n p hp
  let d := fun i => p i - p (i-1)
  have hv (i : ℕ) (hi : i ≤ n) :
      ∃ u ∈ closure (K (p i)), support K (p i) (d i) = ⟪d i,u⟫ := by
    obtain ⟨ha,hb⟩ := h _ (hp i hi)
    exact support_max ha (fun _ hv => (hb _ hv).1) _
  choose! V hV using hv
  refine ⟨fun i => -V i,?_,?_⟩
  · intro i hi
    have hh : IsClosed {u : E | ‖u‖ ≤ C*‖p i‖ ∧ ⟪p i,u⟫ ≥ ‖p i‖^2/2 ∧
        0 ≤ fderiv ℝ F (p i) u} := by
      rw [Set.ofPred_and,Set.ofPred_and]
      refine IsClosed.inter (isClosed_le continuous_norm continuous_const) ?_
      refine IsClosed.inter ?_ (isClosed_le continuous_const (fderiv ℝ F (p i)).continuous)
      exact isClosed_le (continuous_const (y := ‖p i‖^2/2))
        (show Continuous (fun u : E => ⟪p i,u⟫) from continuous_const.inner continuous_id)
    have he := closure_minimal (fun u hu => (h _ (hp i hi)).2 u hu) hh (hV i hi).1
    rw [norm_neg,inner_neg_right,map_neg]
    exact ⟨he.1,by linarith only [he.2.1],neg_nonpos.mpr he.2.2⟩
  intro i hi
  let w := p (i+1)-p i
  have ha : support K (p (i+1)) w = ⟪w,V (i+1)⟫ := (hV (i+1) hi).2
  have hb := le_support (fun u hu => ((h _ (hp i hi.le)).2 u hu).1)
    w (hV i hi.le).1
  have hd := hpair _ (hp i hi.le) _ (hp _ hi)
  change ‖w‖^2/2 ≤ support K (p (i+1)) w - support K (p i) w at hd
  change ⟪w, -V (i+1) - -V i⟫ ≤ -‖w‖^2/2
  rw [inner_sub_right,inner_neg_right,inner_neg_right]
  linarith only [ha,hb,hd]

end UniqueCFT.Rigidity.Velocity
end
