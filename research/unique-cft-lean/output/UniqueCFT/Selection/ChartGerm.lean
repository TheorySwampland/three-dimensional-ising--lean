module

public import UniqueCFT.Selection.ChartEnergy
public import UniqueCFT.Selection.ChartHyperbolic
public import UniqueCFT.Analysis.Rigidity.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local center potential controls the full orbit. All transverse
costs and the bound on the energy are consequences of the splitting
and strict differentiability of the update at one fixed point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter Selection
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E → E} {q : E} (M : Germ T q)
    (g : Gauge M.split) (H : Center M.drift)

def state (y : E) : SplitState where
  drift := M.f y
  stable := M.s g y
  unstable := M.u g y
  potential := H.H (M.coordinate y)
  drift_nonneg := norm_nonneg _
  stable_nonneg := g.nonneg _
  unstable_nonneg := g.nonneg _

def constant := M.K g + H.b

def gap := min g.gap H.a

theorem constant_large : 3 ≤ M.constant g H :=
  M.K_large g |>.trans (le_add_of_nonneg_right H.slope_pos.le)

theorem positive : 0 < M.gap g H := lt_min g.pos H.pos

def control : SplitControl where
  p := H.p
  gap := M.gap g H
  B := M.constant g H
  error := M.gap g H / 6 / (1 + 6 * M.constant g H)
  half := H.half
  lt_one := H.lt_one
  pos := M.positive g H
  le_one := (min_le_left _ _).trans g.small
  growth := (show (1:ℝ) ≤ 3 by norm_num).trans (M.constant_large g H)
  error_nonneg := by
    have := M.positive g H
    have hc : 0 < M.constant g H := (by norm_num : (0:ℝ) < 3).trans_le (M.constant_large g H)
    positivity
  small := by
    have hc : 0 < M.constant g H := (by norm_num : (0:ℝ) < 3).trans_le (M.constant_large g H)
    exact (mul_div_cancel₀ _ (by positivity : (1+6*M.constant g H) ≠ 0)).le

theorem control_pos : 0 < (M.control g H).error := by
  change 0 < M.gap g H / 6 / (1+6*M.constant g H)
  have := M.positive g H
  have hc : 0 < M.constant g H := (by norm_num : (0:ℝ) < 3).trans_le (M.constant_large g H)
  positivity

theorem local_state : ∀ᶠ y in 𝓝 q, (M.control g H).Local (M.state g H y) := by
  filter_upwards [(M.s_limit g).eventually_le_const zero_lt_one,
    (M.u_limit g).eventually_le_const zero_lt_one,M.potential_slope g H] with y hs hu hp
  exact ⟨hs,hu,hp.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (show 0 ≤ M.K g from
      (by norm_num : (0:ℝ) ≤ 3).trans (M.K_large g))) (M.nonneg g y))⟩

theorem local_bound : ∀ᶠ y in 𝓝 q, |(M.state g H y).energy| ≤ 3 := by
  filter_upwards [M.local_state g H,M.potential_bound H] with y h hp
  let z := M.state g H y
  have hp' : |z.potential| ≤ 1 := hp
  have hs : z.stable ^ 2 ≤ 1 := pow_le_one₀ z.stable_nonneg h.stable
  have hu : z.unstable ^ 2 ≤ 1 := pow_le_one₀ z.unstable_nonneg h.unstable
  change |z.potential + z.unstable^2 - z.stable^2| ≤ _
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hp').1,(abs_le.mp hp').2,hs,hu,
    sq_nonneg z.stable,sq_nonneg z.unstable]

theorem advance :
    ∀ᶠ y in 𝓝 q, (M.control g H).Advance (M.state g H y) (M.state g H (T y)) := by
  have he := M.control_pos g H
  filter_upwards [M.local_state g H,M.gap_limit.eventually (M.local_state g H),
    M.contracting g he,M.potential_gain g H he,M.growth g] with y h h' hu hh hv
  have hg : (M.control g H).gap ≤ g.gap := min_le_left _ _
  have hg' : (M.control g H).gap ≤ H.a := min_le_right _ _
  have hb : M.K g ≤ (M.control g H).B := le_add_of_nonneg_right H.slope_pos.le
  exact ⟨h,h',hu.1.trans (add_le_add
    (mul_le_mul_of_nonneg_right (sub_le_sub_left hg _) (g.nonneg _)) le_rfl),
    hu.2.trans (add_le_add (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hg _) (g.nonneg _)) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_right hg' (sq_nonneg _)) le_rfl).trans hh,
    hv.trans (mul_le_mul_of_nonneg_right hb (M.nonneg g _))⟩

theorem energy (H : Center M.drift) {U : E → E} {D : Set E}
    (hu : ∀ᶠ y in 𝓝 q, y ∈ D → T y = U y) : EnergyAt D U q := by
  obtain ⟨g⟩ := Gauge.exists_gauge M.split
  refine ⟨(M.control g H).power,fun y => (M.state g H y).energy,3,?_⟩
  filter_upwards [M.local_bound g H,M.advance g H,M.speed g,hu] with y hb ha hs he
  refine ⟨hb,fun hy => ?_⟩
  rw [← he hy]
  have hd : 2 ≤ (M.control g H).B :=
    (by norm_num : (2:ℝ) ≤ 3).trans (M.constant_large g H)
  refine ⟨M.v g y,(M.control g H).step ha,?_⟩
  rw [dist_comm,dist_eq_norm]
  exact hs.trans (mul_le_mul_of_nonneg_right hd (M.nonneg g _))

end UniqueCFT.Rigidity.Germ
end
