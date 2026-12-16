module

public import UniqueCFT.Geometry.Wedge.Translation
import UniqueCFT.Entropy.WordDiagonal
import Mathlib.Tactic.Positivity

/-! A monotone real family of concrete von Neumann algebras can fail
to agree with its right intersection only at countably many parameters.
The countable basis is taken on a product of vector spaces. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Table

open Filter TopologicalSpace Set Geometry.Wedge
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Agreement with the intersection of every strictly larger algebra. -/
def RightRegular (M : ℝ → VonNeumannAlgebra H) (r : ℝ) :=
  IsGLB (M '' Ioi r) (M r)

variable [SeparableSpace H]

private def sample (A : H →L[ℂ] H) (i : ℕ) := A (denseSeq H i)

private def tests (M : VonNeumannAlgebra H) : Set (ℕ → H) :=
  sample '' {A : H →L[ℂ] H | A ∈ M ∧ ‖A‖ ≤ 1}

private theorem mem_of_test_closure {A : H →L[ℂ] H} {M : VonNeumannAlgebra H}
    (ha : sample A ∈ closure (tests M)) : A ∈ M := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp ha
  choose a hm he using hu
  refine mem_of_strong (A := a) (l := atTop)
    (Eventually.of_forall fun n => (hm n).1) ?_
  apply Entropy.PulseWord.Algebra.strong_of_dense (denseRange_denseSeq H)
    zero_le_one (fun n => (hm n).2)
  intro i
  refine (tendsto_pi_nhds.mp ht i).congr fun n => ?_
  rw [← he n]
  rfl

private theorem separating_test {M : ℝ → VonNeumannAlgebra H} (hm : Monotone M)
    {r : ℝ} (h : ¬ RightRegular M r) :
    ∃ B ∈ countableBasis (ℕ → H), Disjoint B (tests (M r)) ∧
      ∀ t > r, ¬ Disjoint B (tests (M t)) := by
  have he : ∃ A : H →L[ℂ] H, A ∉ M r ∧ ∀ t > r, A ∈ M t := by
    by_contra! hn
    apply h
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact hm (le_of_lt ht)
    · intro P hp A hA
      by_contra hA'
      obtain ⟨t, ht, he⟩ := hn A hA'
      exact he (hp (mem_image_of_mem _ ht) hA)
  obtain ⟨A, ha, ht⟩ := he
  let C := ‖A‖ + 1
  have hc : 0 < C := by unfold C; positivity
  let T := C⁻¹ • A
  have hb : ‖T‖ ≤ 1 := by
    rw [show T = C⁻¹ • A from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hc), inv_mul_le_iff₀ hc, mul_one]
    exact le_add_of_nonneg_right zero_le_one
  have hs : sample T ∉ closure (tests (M r)) := by
    intro hT
    have hv := Entropy.PulseWord.Algebra.Uniform.smul_mem_real (mem_of_test_closure hT) C
    exact ha (by simpa only [T, smul_inv_smul₀ hc.ne'] using hv)
  obtain ⟨B, hB, hT, hh⟩ := (isBasis_countableBasis (ℕ → H)).exists_subset_of_mem_open
    (show sample T ∈ (closure (tests (M r)))ᶜ from hs) isClosed_closure.isOpen_compl
  refine ⟨B, hB, Set.disjoint_left.mpr (fun _ hu hv => hh hu (subset_closure hv)), ?_⟩
  intro t hrt
  exact fun hD => Set.disjoint_left.mp hD hT
    ⟨T, ⟨Entropy.PulseWord.Algebra.Uniform.smul_mem_real (ht t hrt) _, hb⟩, rfl⟩

theorem countable_jump {M : ℝ → VonNeumannAlgebra H} (hm : Monotone M) :
    {r | ¬ RightRegular M r}.Countable := by
  let J := {r | ¬ RightRegular M r}
  choose B hB hd hu using fun r : J => separating_test hm r.property
  let b (r : J) : countableBasis (ℕ → H) := ⟨B r, hB r⟩
  suffices Function.Injective b from this.countable
  intro r s he
  have hb : B r = B s := congrArg Subtype.val he
  rcases lt_trichotomy r.val s.val with h | h | h
  · exact (hu r s.val h (hb.symm ▸ hd s)).elim
  · exact Subtype.ext h
  · exact (hu s r.val h (hb ▸ hd r)).elim

end UniqueCFT.Modular.Table
end
