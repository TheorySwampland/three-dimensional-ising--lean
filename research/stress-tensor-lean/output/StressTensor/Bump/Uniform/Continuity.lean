module

public import StressTensor.Bump.Uniform.Space
import Mathlib.Topology.Baire.Lemmas

/-! A bound by finitely many derivatives implies continuity on the
compact-support domain. Baire gives one neighborhood on which all the
readings are bounded by a common number. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

def LinearOn (L : Reading) (K : Set (Point 2)) (tf : Bool) : Prop :=
  ∀ F G, Test K tf F → Test K tf G → ∀ c : ℝ, L (fun x => F x - c • G x) = L F - c * L G

def Jets (H : Window) (N : ℕ) (b : ℝ) : Prop :=
  ∀ (i j : Fin 3) (n : ℕ), n ≤ N → ∀ x : Point 2,
    ‖iteratedFDeriv ℝ n (fun y => H y i j) x‖ ≤ b

def Estimate (L : Reading) (K : Set (Point 2)) (tf : Bool) (N : ℕ) (C : ℝ) : Prop :=
  ∀ H, Test K tf H → ∀ b : ℝ, 0 ≤ b → Jets H N b → |L H| ≤ C * b

def FiniteOrder (L : Reading) (K : Set (Point 2)) (tf : Bool) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ Estimate L K tf N C

variable {K : Set (Point 2)} {tf : Bool} {L : Reading}

theorem eventually_small (u : ↥(carrier K tf)) (N : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ v in 𝓝 u, Jets (fun x => read v.val x - read u.val x) N b := by
  have he : ∀ᶠ v in 𝓝 u, ∀ i j : Fin 3, ∀ n : Fin (N + 1),
      SchwartzMap.seminorm ℝ 0 n.val (v.val i j - u.val i j) < b := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun n => ?_
    have hc : Continuous (fun v : ↥(carrier K tf) => v.val i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp continuous_subtypeVal)
    exact ((schwartz_withSeminorms ℝ (Point 2) ℝ).tendsto_nhds _ _).mp
      (hc.tendsto u) (0, n.val) _ hb
  filter_upwards [he] with v hv
  intro i j n hn x
  exact (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (v.val i j - u.val i j) n x).trans
    (hv i j ⟨n, Nat.lt_succ_of_le hn⟩).le

theorem continuous_reading (hK : IsCompact K) (hL : LinearOn L K tf)
    (ho : FiniteOrder L K tf) : Continuous fun u : ↥(carrier K tf) => L (read u.val) := by
  obtain ⟨N, C, hC, h⟩ := ho
  refine continuous_iff_continuousAt.mpr fun u => Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hb := div_pos hε hp
  filter_upwards [eventually_small u N hb] with v hv
  have hh := h _ ((read_test hK v).sub (read_test hK u) 1) _ hb.le
    (by simpa only [one_smul] using hv)
  rw [hL _ _ (read_test hK v) (read_test hK u), one_mul] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt ((mul_lt_mul_of_pos_right (lt_add_one C) hb).trans_eq
    (mul_div_cancel₀ ε hp.ne'))

theorem local_bound {ι : Type*} (hK : IsCompact K) (L : ι → Reading)
    (hL : ∀ i, LinearOn (L i) K tf) (ho : ∀ i, FiniteOrder (L i) K tf)
    (hb : ∀ H, Test K tf H → ∃ C : ℝ, ∀ i, |L i H| ≤ C) :
    ∃ (u : ↥(carrier K tf)) (B : ℝ), 0 ≤ B ∧
      ∀ᶠ v in 𝓝 u, ∀ i, |L i (read v.val)| ≤ B := by
  have : BaireSpace ↥(carrier K tf) := baire K tf
  have : Nonempty ↥(carrier K tf) := ⟨(Test.zero K tf).pack⟩
  let S := fun n : ℕ => {v : ↥(carrier K tf) | ∀ i, |L i (read v.val)| ≤ n}
  have hc (n) : IsClosed (S n) := by
    simp only [S, Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le (continuous_reading hK (hL i) (ho i)).abs continuous_const
  have ht : ⋃ n, S n = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun u => ?_
    obtain ⟨C, hC⟩ := hb _ (read_test hK u)
    obtain ⟨n, hn⟩ := exists_nat_gt C
    exact Set.mem_iUnion.mpr ⟨n, fun i => (hC i).trans hn.le⟩
  obtain ⟨n, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hc ht
  exact ⟨u, n, Nat.cast_nonneg _, mem_interior_iff_mem_nhds.mp hu⟩

end StressTensor.Bump.Uniform
end
