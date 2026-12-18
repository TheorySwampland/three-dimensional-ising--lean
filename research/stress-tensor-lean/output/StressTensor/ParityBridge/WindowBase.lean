module

public import StressTensor.Cone.Turn
public import StressTensor.Orbit.Seed
import StressTensor.Mirror.Reflection
import UniqueCFT.Lattice.Report.Spatial.CubeAxes

/-! Spatial windows for a pair on one orbit. Distinct translates of
the entire support are uniformly separated. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open QFTInfra.Foundation UniqueCFT.Radial StressTensor.Separation
open UniqueCFT.Report.Spatial (Cube)
open Real (exp exp_pos)

structure Window (d : Fin 4) (R : ℝ) (f : Point 2 → ℝ) : Prop where
  nonzero : d ≠ 0
  positive : 0 < R
  continuous : Continuous f
  support : ∀ x, f x ≠ 0 → ‖x‖ ≤ R
  gap : ∃ δ : ℝ, 0 < δ ∧ ∀ x y, f x ≠ 0 → f y ≠ 0 →
    ∀ g h : Fin 4, g ≠ h → δ ≤ ‖act g x - act h y‖

variable {d : Fin 4} {R : ℝ} {f : Point 2 → ℝ}
    {v : Point 2} {e : Equiv.Perm (Fin 4)}

theorem Window.compact (hw : Window d R f) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hw.support x hx

theorem Window.bound (hw : Window d R f) : ∃ B : ℝ, 0 < B ∧ ∀ x, |f x| ≤ B := by
  obtain ⟨B,hB⟩ := hw.compact.isCompact.bddAbove_image hw.continuous.abs.continuousOn
  refine ⟨max 1 B,lt_max_of_lt_left one_pos,fun x => ?_⟩
  by_cases h : f x = 0
  · rw [h, abs_zero]
    exact le_max_of_le_left zero_le_one
  exact le_max_of_le_right (hB (Set.mem_image_of_mem _ (subset_tsupport f h)))

theorem Window.single_gap (hw : Window d R f) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g x, f x ≠ 0 → δ ≤ ‖act g x - act (op g d) x‖ := by
  obtain ⟨δ,hδ,h⟩ := hw.gap
  refine ⟨δ,hδ,fun g x hx => h x x hx hx g (op g d) ?_⟩
  intro he
  apply hw.nonzero
  have hh := congrArg (fun a => op g a) he
  simpa only [op_self, ← op_assoc, zero_op] using hh.symm

theorem Turn.norm (ht : Turn v e) (x : Point 2) : ‖(mirror v).motion x‖ = ‖x‖ := by
  cases ht with
  | third =>
    rw [← Mirror.implements_axis 2 x]
    exact Cube.norm _ x
  | swap =>
    rw [← Mirror.implements_swap (i := 0) (j := 1) (by decide) x]
    exact Cube.norm _ x

theorem Turn.dist_norm (ht : Turn v e) (x y : Point 2) :
    ‖(mirror v).motion x - (mirror v).motion y‖ = ‖x-y‖ := by
  rw [← mirror_sub, ht.norm]

theorem Window.turn (hw : Window d R f) (ht : Turn v e) :
    Window (e d) R (f ∘ (mirror v).motion) := by
  have hz : e 0 = 0 := by simpa only [op_self] using ht.op 0 0
  refine ⟨(e.injective.ne hw.nonzero).trans_eq hz,hw.positive,
    hw.continuous.comp (mirror v).motion.continuous,fun x hx => ?_,?_⟩
  · rw [← ht.norm x]
    exact hw.support _ hx
  obtain ⟨δ,hδ,h⟩ := hw.gap
  refine ⟨δ,hδ,fun x y hx hy g a hg => ?_⟩
  rw [← ht.dist_norm (act g x) (act a y), ht.act, ht.act]
  exact h _ _ hx hy _ _ (e.injective.ne hg)

/-- The inverse volume Jacobian and the two magnetic scaling factors. -/
def scaleWeight (Δ s : ℝ) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ((exp (-s)) ^ 3)⁻¹ * (exp (-s*Δ)) ^ 2 * f ((exp (-s))⁻¹ • x)

theorem Window.scale (hw : Window d R f) (Δ s : ℝ) :
    Window d (exp (-s)*R) (scaleWeight Δ s f) := by
  let k := exp (-s)
  have hk : 0 < k := exp_pos _
  have hn (x : Point 2) (hx : scaleWeight Δ s f x ≠ 0) : f (k⁻¹ • x) ≠ 0 :=
    fun h => hx (mul_eq_zero_of_right _ h)
  refine ⟨hw.nonzero, mul_pos hk hw.positive, ?_, ?_, ?_⟩
  · exact continuous_const.mul (hw.continuous.comp (continuous_const_smul _))
  · intro x hx
    have h := hw.support _ (hn x hx)
    rwa [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hk).le, inv_mul_le_iff₀ hk] at h
  obtain ⟨δ,hδ,h⟩ := hw.gap
  refine ⟨k*δ,mul_pos hk hδ,fun x y hx hy g a hg => ?_⟩
  have h' := h _ _ (hn x hx) (hn y hy) g a hg
  rwa [act_smul, act_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hk).le, le_inv_mul_iff₀ hk] at h'

end StressTensor.Cone
end
