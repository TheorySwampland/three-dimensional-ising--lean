module

public import UniqueCFT.Lattice.Report.Restart.Slope
public import UniqueCFT.Lattice.Report.Restart.Window
public import UniqueCFT.Lattice.Report.Restart.Letter
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the response to relative rescaling before choosing the
protocol. The threshold on the block width can depend on the protocol.
The limiting bound uses only the fixed finite family of tests. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open MeasureTheory Mixing QFTModel.Ising3D Response Response.Block Filter Set
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n N : ℕ} {g : Fin N → RealTest} {B α β : ℝ}

theorem uniform_moment (ν : CriticalState) (p : NormalizationTest) (f : RealTest)
    (hf : HasCompactSupport ⇑f ∧ tsupport ⇑f ⊆ Metric.ball 0 (1/2)) :
    ∃ M : ℝ, 0 < M ∧ ∀ P : Protocol ν p, ∀ᶠ n : ℕ in atTop, ∀ s, ∀ W : Allowed P s,
      (∫ σ, power W n f σ ∂ν.val.toMeasure) ≤ M := by
  obtain ⟨r,hr,hs⟩ := exists_lt_subset_ball hf.1.isClosed hf.2
  have ht := hs.trans Metric.ball_subset_closedBall
  obtain ⟨D,hD,hu⟩ := unit_bound ν p
  obtain ⟨A,hA,hW⟩ := exists_window_bound ν
  refine ⟨2*(1+D*(A*(supBound f)^2)),by positivity,?_⟩
  intro P
  obtain ⟨θ,hθ,h⟩ := P.window_square
  obtain ⟨C,_,hC⟩ := h r hr f ht
  have h₀ : Tendsto (fun n : ℕ => (n:ℝ)^(-θ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hh := h₀.const_mul C
  rw [mul_zero] at hh
  filter_upwards [hC,hu,eventual_margin hr,eventually_gt_atTop 0,hh.eventually_le_const one_pos]
    with n he hl hm hn hsmall s W
  obtain ⟨hp,hq⟩ := hl s W.pos
  exact (window_bound W hn hm ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add ((he s W).2.trans hsmall) (target_second hW hA hp hq W.pos hn hm ht)) zero_le_two)

theorem Slope.block (h : Slope P B g) (hB : 0 ≤ B) (W : Allowed P s)
    (i : P.menu.I) (b : P.menu.A) (x : Table n P.menu.A)
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) :
    |((P.menu.rule i).block n (α*W.referenceGain n) P.menu.mark x).mass b -
     ((P.menu.rule i).block n (β*W.referenceGain n) P.menu.mark x).mass b| ≤
      B * (1 + ∑ j, (1 + (W.referenceGain n * U n (g j) P.menu.mark x)^2)) * |α-β| := by
  let X := tableField n (W.referenceGain n) P.menu.mark x
  have he (t : ℝ) : (P.menu.rule i).sensor.read (t • X) =
      (P.menu.rule i).block n (t*W.referenceGain n) P.menu.mark x := by
    change (P.menu.rule i).law (fun j => t * X ((P.menu.rule i).test j)) = _
    simp only [X,tableField_apply,Formula.block,mul_assoc]
  have hh := h i b X α ha β hb
  rw [he,he] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Finset.sum_le_sum ?_)) hB) (abs_nonneg _))
  intro j _
  rw [show X (g j) = _ from tableField_apply _ _ _ _ _]
  exact (show ∀ z : ℝ, |z| ≤ 1 + z^2 from fun z => by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (z-1),sq_nonneg (z+1)]) _

theorem Slope.point (h : Slope P B g) (hB : 0 ≤ B) (W : Allowed P s)
    (n : ℕ) (i : P.menu.I) (b : P.menu.A) (σ : SpinConfiguration)
    (ha : α ∈ Icc (1/2:ℝ) 2) (hb : β ∈ Icc (1/2:ℝ) 2) :
    |(W.output n i (α*W.referenceGain n) σ).mass b -
     (W.output n i (β*W.referenceGain n) σ).mass b| ≤
      B * (1 + ∑ j, (1 + power W n (g j) σ)) * |α-β| := by
  rw [Allowed.output,Allowed.output,Formula.effective,Formula.effective,
    Law.bind_mass,Law.bind_mass,← Law.mean_sub]
  refine ((Law.abs_mean_le _ _).trans (Law.mean_mono _
    (fun x => h.block hB W i b x ha hb))).trans_eq ?_
  rw [Law.mean_mul_const,Law.mean_const_mul,Law.mean_add,Law.mean_const,
    Law.mean_sum _ _ (fun j x => 1 + (W.referenceGain n * U n (g j) P.menu.mark x)^2)]
  simp only [Law.mean_add,Law.mean_const,power]

end UniqueCFT.Report.Restart
end
