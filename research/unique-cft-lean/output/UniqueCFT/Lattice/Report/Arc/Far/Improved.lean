module

public import UniqueCFT.Lattice.Report.Arc.Far.Uniform
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Preserve a strict decay margin under uniform boundedness.
Baire category first fixes a common excess exponent on a neighborhood.
Linearity propagates it to each test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc.Far

open QFTModel.Ising3D Null Rigidity.Profile TopologicalSpace Filter Set
open scoped Topology Classical TensorProduct

variable {d : ℝ}

theorem uniform_exponent {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [BaireSpace E] (F : Site → E →ₗ[ℝ] ℝ) (hF : ∀ z, Continuous (F z))
    (h : ∀ x, Beyond d (fun z => F z x)) :
    ∃ s > d, ∀ x, ∃ C : ℝ, ∀ z, 1 ≤ ‖realPoint z‖ → ‖realPoint z‖^s * |F z x| ≤ C := by
  let a := fun n : ℕ => d + 1 / ((n:ℝ)+1)
  let S (i : ℕ × ℕ) := {x : E | ∀ z, 1 ≤ ‖realPoint z‖ →
    ‖realPoint z‖^(a i.1) * |F z x| ≤ (i.2:ℝ)}
  have hc (i) : IsClosed (S i) := by
    unfold S
    simp only [ofPred_forall]
    exact isClosed_iInter fun z => isClosed_iInter fun _ =>
      isClosed_le (continuous_const.mul (hF z).abs) continuous_const
  have hu : ⋃ i, S i = univ := by
    refine eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨s,hs,C,hC,hx⟩ := h x
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hs)
    obtain ⟨m,hm⟩ := exists_nat_gt C
    have ha : a n ≤ s := by unfold a; linarith
    refine mem_iUnion.mpr ⟨(n,m),fun z hz => ?_⟩
    have he := Beyond.weaken ha hC hx z hz
    rw [Real.norm_eq_abs,Real.rpow_neg (norm_nonneg _),←div_eq_mul_inv,
      le_div_iff₀' (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _)] at he
    exact he.trans hm.le
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  refine ⟨a i.1,lt_add_of_pos_right _ (by positivity),fun y => ?_⟩
  have hh : Continuous (fun t : ℝ => x + t • y) := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto (fun t : ℝ => x + t • y) (𝓝[>] 0) (𝓝 x) :=
    by simpa [ContinuousWithinAt] using hh.continuousWithinAt (x := 0) (s := Ioi 0)
  obtain ⟨t,hy,hp⟩ := ((ht.eventually (mem_interior_iff_mem_nhds.mp hx)).and
    (eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  change 0 < t at hp
  refine ⟨((i.2:ℝ)+i.2)/t,fun z hz => ?_⟩
  have hb := add_le_add (hy z hz) (interior_subset hx z hz)
  rw [← mul_add,map_add,map_smul,smul_eq_mul] at hb
  rw [le_div_iff₀ hp,mul_assoc,←abs_of_pos hp,←abs_mul,mul_comm (F z y)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (norm_nonneg _) _)) hb
  simpa only [add_sub_cancel_left] using abs_sub (F z x + t * F z y) (F z x)

end UniqueCFT.Report.Arc.Far
end
