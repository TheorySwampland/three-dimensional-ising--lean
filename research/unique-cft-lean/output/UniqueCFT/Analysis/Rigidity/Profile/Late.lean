module

public import UniqueCFT.Analysis.Rigidity.Profile.Slot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite set of scalar tests can share a starting order even
when the required difference order depends on the test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι τ κ V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedAddCommGroup W]
    {p : τ → Grid ι → ℝ} {F : τ → ℕ → Grid ι → V}

def Late (p : τ → Grid ι → ℝ) (F : τ → ℕ → Grid ι → V) : Prop :=
  ∃ Q : ℕ, ∀ t, ∃ N : ℕ, ∀ n ≥ N, ∃ K : ℝ, 0 ≤ K ∧
    ∀ z, p t z * ‖F t n z‖ ≤ K * extent z ^ Q

theorem Late.assemble [Fintype κ] {G : κ → τ → ℕ → Grid ι → W} (c : κ → ℝ)
    (hc : ∀ i, 0 ≤ c i) (h : ∀ i, Late p (G i))
    (hn : ∀ t n z, ‖F t n z‖ ≤ ∑ i, c i * ‖G i t n z‖) :
    Late p F := by
  classical
  unfold Late at h
  choose Q hQ using h
  let D := Finset.univ.sup Q
  refine ⟨D,fun t => ?_⟩
  choose N hN using fun i => hQ i t
  refine ⟨Finset.univ.sup N,fun n hn' => ?_⟩
  choose K hK hk using fun i => hN i n
    ((Finset.le_sup (f := N) (Finset.mem_univ i)).trans hn')
  have h₀ : 0 ≤ ∑ i, c i * K i := Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (hK i)
  refine ⟨_,h₀,fun z => ?_⟩
  rcases le_total 0 (p t z) with hp|hp
  · refine (mul_le_mul_of_nonneg_left (hn t n z) hp).trans ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    have hl : 1 ≤ extent z := le_add_of_nonneg_right (norm_nonneg _)
    have he : extent z^(Q i) ≤ extent z^D :=
      pow_le_pow_right₀ hl (Finset.le_sup (f := Q) hi)
    rw [mul_left_comm,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hk i z).trans
      (mul_le_mul_of_nonneg_left he (hK i))) (hc i)
  exact (mul_nonpos_of_nonpos_of_nonneg hp (norm_nonneg _)).trans
    (mul_nonneg h₀ (pow_nonneg (extent_pos z).le _))

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem Late.of_dual (h : ∀ l : V →ₗ[ℝ] ℝ, Late p (fun t n z => l (F t n z))) :
    Late p F := by
  let b := Module.finBasis ℝ V
  apply Late.assemble (G := fun i t n z => b.coord i (F t n z))
    (fun i => ‖b i‖) (fun i => norm_nonneg _) (fun i => h _)
  intro t n z
  conv_lhs => rw [← b.sum_repr (F t n z)]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_comm]
  exact le_rfl

variable [NormedSpace ℝ W]

theorem Late.of_apply {G : τ → ℕ → Grid ι → V →L[ℝ] W}
    (h : ∀ v, Late p (fun t n z => G t n z v)) :
    Late p G := by
  let b := Module.finBasis ℝ V
  let L := fun i => (b.coord i).toContinuousLinearMap
  apply Late.assemble (G := fun i t n z => G t n z (b i))
    (fun i => ‖L i‖) (fun i => norm_nonneg _) (fun i => h _)
  intro t n z
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => by positivity)
  intro v
  conv_lhs => rw [← b.sum_repr v,map_sum]
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  rw [map_smul,norm_smul,mul_right_comm ‖L i‖]
  exact mul_le_mul_of_nonneg_right ((L i).le_opNorm _) (norm_nonneg _)

end UniqueCFT.Rigidity.Profile
end
