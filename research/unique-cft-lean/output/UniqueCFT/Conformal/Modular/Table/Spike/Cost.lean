module

public import UniqueCFT.Conformal.Modular.Table.Spike.Move
public import UniqueCFT.Conformal.Pressure.Cost.Energy
public import UniqueCFT.Conformal.Pressure.Displacement
public import UniqueCFT.Conformal.Pressure.Average.Energy
import Mathlib.Tactic.Positivity

/-! A single finite form-energy bound controls the sum of the squared
displacements of arbitrary nonnegative profiles with bounded sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table.Spike

open Geometry.Wedge Entropy.Pressure UniqueCFT.Modular.Inclusion Filter
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G} {f g : Profile} {y : H}

theorem bounded_cost (K : Kinematics G) (hg : Direction g) (x : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : H, dist x y < ε ∧ cost (directionAxis K g) y ≠ ⊤ := by
  have h := directionAxis_real K hg
  obtain ⟨r,hr,he⟩ := ((eventually_mem_nhdsWithin).and
    ((Metric.tendsto_nhds.mp (average_tendsto h x)) _ hε)).exists
  exact ⟨_, (dist_comm _ _).trans_lt he, cost_average_ne_top h hr x⟩

theorem displacement (hf : Direction f) (hy : cost (directionAxis K f) y ≠ ⊤) (t : ℝ) :
    dist (K.system.flow f t y) y ^ 2 ≤ 2 * |t| * (cost (directionAxis K f) y).toReal := by
  have ht : dist (K.system.flow f t y) y = dist (K.system.flow f |t| y) y := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Flow.neg]
      let A := K.system.flow f t
      change dist (A y) y = dist (A.symm y) y
      rw [← A.isometry.dist_eq (A.symm y) y, A.apply_symm_apply, dist_comm]
  rw [ht, dist_eq_norm]
  exact shift_le (directionAxis_real K hf) hy (abs_nonneg _)

variable (D : CutData K.system)
include D

theorem cost_mono (hf : Direction f) (hg : Direction g) (h : f ≤ g) (y : H) :
    cost (directionAxis K f) y ≤ cost (directionAxis K g) y := by
  obtain ⟨A,hA⟩ := hg.bounded
  have he : Direction (g-f) :=
    ⟨sub_nonneg.mpr h,hg.continuous.sub hf.continuous,
      A,fun x => (sub_le_self _ (hf.nonneg x)).trans (hA x)⟩
  have hx := direction_add D hf he y
  rw [add_sub_cancel] at hx
  exact (le_add_right le_rfl).trans_eq hx.symm

theorem sum_cost {ι : Type*} {s : Finset ι} {a : ι → Profile}
    (ha : ∀ i ∈ s, Direction (a i)) (hg : Direction g)
    (h : (∑ i ∈ s, a i) ≤ g) (y : H) :
    ∑ i ∈ s, cost (directionAxis K (a i)) y ≤ cost (directionAxis K g) y := by
  classical
  refine le_trans ?_ (cost_mono D (Direction.sum ha) hg h y)
  clear h
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero_le
  | @insert i s hi ih =>
    have hs : ∀ j ∈ s, Direction (a j) := fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      direction_add D (ha i (Finset.mem_insert_self _ _)) (Direction.sum hs)]
    exact add_le_add le_rfl (ih hs)

theorem sum_displacement {ι : Type*} {s : Finset ι} {a : ι → Profile}
    (ha : ∀ i ∈ s, Direction (a i)) (hg : Direction g)
    (h : (∑ i ∈ s, a i) ≤ g) (hy : cost (directionAxis K g) y ≠ ⊤) (t : ℝ) :
    ∑ i ∈ s, dist (K.system.flow (a i) t y) y ^ 2 ≤
      2 * |t| * (cost (directionAxis K g) y).toReal := by
  have hc := sum_cost D ha hg h y
  have hi (i : ι) (hᵢ : i ∈ s) : cost (directionAxis K (a i)) y ≠ ⊤ :=
    ne_top_of_le_ne_top hy ((Finset.single_le_sum (fun _ _ => zero_le) hᵢ).trans hc)
  have ht := ENNReal.toReal_mono hy hc
  rw [ENNReal.toReal_sum hi] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hᵢ => displacement (ha i hᵢ) (hi i hᵢ) t

end UniqueCFT.Modular.Table.Spike
end
