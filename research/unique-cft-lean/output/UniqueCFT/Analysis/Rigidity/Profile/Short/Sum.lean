module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Pair
import Mathlib.Tactic.Positivity

/-! The number of retained channels is finite and may change with
the requested precision. A common loss suffices for their sum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set
open scoped ContDiff

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {b : ℕ} {S : Set (Config ι)} {i : ι}
    {F G : Config (Option ι) → V}

theorem Bounds.zero (b : ℕ) (S : Set (Config ι)) (i : ι) :
    Bounds b S i (fun _ => (0 : V)) := by
  refine ⟨0,fun _ => ⟨1,0,one_pos,le_rfl,?_⟩⟩
  intro n x hx y ha hr hu
  refine ⟨contDiffAt_const,fun j => ?_⟩
  simp

theorem Bounds.sub (hf : Bounds b S i F) (hg : Bounds b S i G) (hb : 2 ≤ b) :
    Bounds b S i (fun y => F y - G y) := by
  obtain ⟨Q,hQ⟩ := hf
  obtain ⟨R,hR⟩ := hg
  refine ⟨max Q R,fun p => ?_⟩
  obtain ⟨r,D,hr,hD,h₀⟩ := hQ p
  obtain ⟨s,E,hs,hE,h₁⟩ := hR p
  refine ⟨min r s,D+E,lt_min hr hs,add_nonneg hD hE,?_⟩
  intro n x hx y ha hu hd
  obtain ⟨hf,hF⟩ := h₀ n x hx y (le_min_iff.mp ha).1 (le_min_iff.mp hu).1 hd
  obtain ⟨hg,hG⟩ := h₁ n x hx y (le_min_iff.mp ha).2 (le_min_iff.mp hu).2 hd
  have hn : 0 ≤ radius i y := norm_nonneg _
  have ht : 1 ≤ (b:ℝ)^n := one_le_pow₀ (base_one hb).le
  refine ⟨hf.sub hg,fun j => ?_⟩
  rw [iteratedDeriv_fun_sub ((along_axis hf j).of_le (by simp))
    ((along_axis hg j).of_le (by simp)),add_mul,add_div]
  refine (norm_sub_le _ _).trans (add_le_add ((hF j).trans ?_) ((hG j).trans ?_))
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ ht (le_max_left _ _)) hD) (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht (le_max_right _ _)) hE) (by positivity)

theorem Bounds.add (hf : Bounds b S i F) (hg : Bounds b S i G) (hb : 2 ≤ b) :
    Bounds b S i (fun y => F y + G y) := by
  simpa only [zero_sub,sub_neg_eq_add] using hf.sub ((Bounds.zero _ _ _).sub hg hb) hb

theorem Bounds.sum {α : Type*} (s : Finset α) (T : α → Config (Option ι) → V)
    (ht : ∀ a ∈ s, Bounds b S i (T a)) (hb : 2 ≤ b) :
    Bounds b S i (fun y => ∑ a ∈ s, T a y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Bounds.zero (V := V) b S i)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (ht a (Finset.mem_insert_self _ _)).add
      (ih fun z hz => ht z (Finset.mem_insert_of_mem hz)) hb

end UniqueCFT.Rigidity.Profile.Short
end
