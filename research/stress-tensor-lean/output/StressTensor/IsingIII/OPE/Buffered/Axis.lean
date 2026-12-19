module

public import StressTensor.Pointwise.Rotation
import UniqueCFT.Analysis.HarmonicProfile
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A finite family of proper rotations separates all marked points
in projection and keeps both directions away from the transverse plane.
The rotation can depend on the configuration and its two directions. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Pointwise.Rotation
open scoped Topology

variable {n : ℕ} {K : Set (Config 2 n)}

private theorem det_turn (t : ℝ) : (turn t).det = 1 := by
  have h : 0 < 1 + 3 * t ^ 2 := by positivity
  rw [Matrix.det_fin_three]
  norm_num [turn]
  unfold a b c
  field_simp
  ring

private theorem compact_unit : IsCompact {v : Point 2 | radius v = 1} := by
  have hr : Continuous (radius : Point 2 → ℝ) := by
    unfold radius
    fun_prop
  refine (isCompact_closedBall (0 : Point 2) 1).of_isClosed_subset
    (isClosed_eq hr continuous_const) ?_
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (UniqueCFT.norm_le_euclidean_radius v).trans_eq hv

/-- Each open set remembers a rotation and a strictly positive margin. -/
private def patch (u : ℝ × Set.Ioi (0 : ℝ)) : Set (Config 2 n × Point 2 × Point 2) :=
  {z | (∀ i j, i ≠ j → 4 * u.2.val <
    |(turn u.1).mulVec (z.1 i) 0 - (turn u.1).mulVec (z.1 j) 0|) ∧
    u.2.val < |(turn u.1).mulVec z.2.1 0| ∧ u.2.val < |(turn u.1).mulVec z.2.2 0|}

private theorem patch_open (u : ℝ × Set.Ioi (0 : ℝ)) : IsOpen (patch (n := n) u) := by
  have hq : Continuous (fun v : Point 2 => (turn u.1).mulVec v 0) :=
    (continuous_apply 0).comp (continuous_const.matrix_mulVec continuous_id)
  simp only [patch, Set.ofPred_and, Set.ofPred_forall]
  refine IsOpen.inter ?_ ((isOpen_lt continuous_const (hq.comp continuous_snd.fst).abs).inter
    (isOpen_lt continuous_const (hq.comp continuous_snd.snd).abs))
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => ?_
  exact isOpen_lt continuous_const ((hq.comp ((continuous_apply i).comp continuous_fst)).sub
    (hq.comp ((continuous_apply j).comp continuous_fst))).abs

private theorem mem_patch {x : Config 2 n} (hx : Function.Injective x)
    {e f : Point 2} (he : radius e = 1) (hf : radius f = 1) :
    ∃ u, (x,e,f) ∈ patch u := by
  have hn (v : Point 2) (hv : radius v = 1) : v ≠ 0 := by
    rintro rfl
    norm_num [radius] at hv
  obtain ⟨t,ht,hte,htf⟩ := ((eventually_distinct hx).and
    ((component_nonzero (hn e he) 0).and (component_nonzero (hn f hf) 0))).exists
  have h₀ : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h₄ := h₀.const_mul (4 : ℝ)
  rw [mul_zero] at h₄
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i j, i ≠ j →
      4 * d < |(turn t).mulVec (x i) 0 - (turn t).mulVec (x j) 0| := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
    exact h₄.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr ((ht 0).ne hij)))
  obtain ⟨d,hpos,hgap,h₁,h₂⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin).and (hd.and ((h₀.eventually_lt_const (abs_pos.mpr hte)).and
      (h₀.eventually_lt_const (abs_pos.mpr htf))))).exists
  exact ⟨(t,⟨d,hpos⟩),hgap,h₁,h₂⟩

/-- One finite collection works on the whole compact set, for every
pair of unit vectors. Neither a separation nor an angle between the
two directions is required. -/
theorem finite_axis_cover (hc : IsCompact K) (hi : ∀ x ∈ K, Function.Injective x) :
    ∃ d > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ Q : Finset Tensor,
      (∀ q ∈ Q, q.transpose * q = 1 ∧ q.det = 1) ∧
      ∀ x ∈ K, ∀ e f : Point 2, radius e = 1 → radius f = 1 → ∃ q ∈ Q,
        (∀ i j, i ≠ j → 4 * d < |q.mulVec (x i) 0 - q.mulVec (x j) 0|) ∧
        κ < |q.mulVec e 0| ∧ κ < |q.mulVec f 0| := by
  classical
  have hs := hc.prod (compact_unit.prod compact_unit)
  obtain ⟨s,hcover⟩ := hs.elim_finite_subcover patch patch_open
    (fun z hz => Set.mem_iUnion.mpr (mem_patch (hi z.1 hz.1) hz.2.1 hz.2.2))
  have hsmall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ u ∈ s, d < u.2.val :=
    (eventually_all_finset s).mpr fun u _ => mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds u.2.property)
  obtain ⟨d,hd,hlt⟩ := ((show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from
    self_mem_nhdsWithin).and hsmall).exists
  refine ⟨d,hd,d,hd,s.image (fun u => turn u.1),?_,?_⟩
  · intro q hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨turn_orthogonal _,det_turn _⟩
  intro x hx e f he hf
  obtain ⟨u,hu,hg,h₁,h₂⟩ := Set.mem_iUnion₂.mp (hcover (show
    (x,e,f) ∈ K ×ˢ {v | radius v = 1} ×ˢ {v | radius v = 1} from ⟨hx,he,hf⟩))
  have hl := hlt u hu
  exact ⟨turn u.1,Finset.mem_image_of_mem _ hu,fun i j hij =>
    (mul_lt_mul_of_pos_left hl (by norm_num : (0 : ℝ) < 4)).trans (hg i j hij),
    hl.trans h₁,hl.trans h₂⟩

end StressTensor.IsingIII.OPE.Buffered
