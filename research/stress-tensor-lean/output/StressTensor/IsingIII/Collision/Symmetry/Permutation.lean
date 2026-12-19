module

public import StressTensor.IsingIII.Collision.Symmetry.Direction
import Mathlib.GroupTheory.Perm.Sign

/-! Permutation invariance at a smooth point. Adjacent exchanges reduce
to the two final directions, using local equality before differentiation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Symmetry

open Filter
open scoped ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : E → F} {x : E}

private theorem two_slots (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) f x v =
      iteratedFDeriv ℝ n (along (v (Fin.last n).castSucc) (along (v (Fin.last (n + 1))) f))
        x (Fin.init (Fin.init v)) :=
  (last_slot hf v).trans (last_slot (along_smooth hf _) _)

private theorem swap_final (hf : ContDiffAt ℝ ∞ f x) {n : ℕ} (v : Fin (n + 2) → E) :
    iteratedFDeriv ℝ (n + 2) f x
      (v ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))) =
    iteratedFDeriv ℝ (n + 2) f x v := by
  have he : Fin.init (Fin.init (v ∘ Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))) =
      Fin.init (Fin.init v) := by
    funext i
    simp only [Fin.init_def, Function.comp_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_injective _ |>.ne (Fin.castSucc_ne_last i))
      (Fin.castSucc_ne_last _)]
  rw [two_slots hf, two_slots hf, he]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [((along_comm hf _ _).iteratedFDeriv ℝ n).eq_of_nhds]

private theorem swap_adjacent (hf : ContDiffAt ℝ ∞ f x) {n : ℕ}
    (i : Fin n) (v : Fin (n + 1) → E) :
    iteratedFDeriv ℝ (n + 1) f x (v ∘ Equiv.swap i.castSucc i.succ) =
    iteratedFDeriv ℝ (n + 1) f x v := by
  induction n generalizing f with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => exact swap_final hf v
    | cast i =>
      have hι := Fin.castSucc_injective (n + 1)
      have he : Fin.init (v ∘ Equiv.swap i.castSucc.castSucc i.succ.castSucc) =
          Fin.init v ∘ Equiv.swap i.castSucc i.succ := by
        funext j
        simp only [Fin.init_def, Function.comp_apply, hι.map_swap]
      rw [Fin.succ_castSucc, last_slot hf, last_slot hf, he, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last _).symm (Fin.castSucc_ne_last _).symm]
      exact ih (along_smooth hf _) i _

/-- Symmetry of higher real derivatives for a map smooth at the given
point. The proof does not require an analytic Taylor expansion. -/
theorem permute (hf : ContDiffAt ℝ ∞ f x) {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  cases n with
  | zero => rfl
  | succ n =>
    have hm : σ ∈ Submonoid.closure (Set.range fun i : Fin n =>
        Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      exact Submonoid.mem_top _
    induction hm using Submonoid.closure_induction generalizing v with
    | mem σ h =>
      obtain ⟨i, rfl⟩ := h
      exact swap_adjacent hf i v
    | one => rfl
    | mul σ τ _ _ hσ hτ => exact (hτ (v ∘ σ)).trans (hσ v)

end StressTensor.IsingIII.Collision.Symmetry
end
