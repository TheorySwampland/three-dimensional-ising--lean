module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Eigenspace.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-! An orthonormal family estimate gives a finite list of exponents
up to any prescribed threshold and a strict gap above that threshold. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Module.End
open Real (exp exp_pos)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H}

def exponents (T : H →L[ℝ] H) (L : ℝ) : Set ℝ :=
  {d | 0 ≤ d ∧ d ≤ L ∧ ∃ x : H, x ≠ 0 ∧ T x = exp (-d) • x}

private theorem unit_eigen {d L : ℝ} (hd : d ∈ exponents T L) :
    ∃ x : H, ‖x‖ = 1 ∧ T x = exp (-d) • x := by
  obtain ⟨_,_,x,hx,he⟩ := hd
  have hp := norm_pos_iff.mpr hx
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  · rw [map_smul,he,smul_comm]

private theorem orthogonal {d e : ℝ} (ht : T.IsSymmetric) (hne : d ≠ e)
    {x y : H} (hx : T x = exp (-d) • x) (hy : T y = exp (-e) • y) :
    inner ℝ x y = 0 := by
  have h : exp (-d) ≠ exp (-e) := fun he => hne (neg_injective (Real.exp_injective he))
  exact ht.orthogonalFamily_eigenspaces h ⟨x,mem_eigenspace_iff.mpr hx⟩
    ⟨y,mem_eigenspace_iff.mpr hy⟩

theorem finite_exponents (ht : T.IsSymmetric) {B : ℝ}
    (hb : ∀ {n : ℕ} {u : Fin n → H}, Orthonormal ℝ u → ∑ i, ‖T (u i)‖^2 ≤ B)
    (L : ℝ) : (exponents T L).Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (B / (exp (-L))^2)
  let f : Fin n → exponents T L := fun i => Set.Infinite.natEmbedding _ hi i.val
  have hf : Function.Injective f :=
    (Set.Infinite.natEmbedding _ hi).injective.comp Fin.val_injective
  choose u hu he using fun i => unit_eigen (f i).property
  have ho : Orthonormal ℝ u := by
    refine ⟨hu,fun i j hij => orthogonal ht ?_ (he i) (he j)⟩
    exact fun eq => hij (hf (Subtype.ext eq))
  apply ((div_lt_iff₀ (sq_pos_of_pos (exp_pos _))).mp hn).not_ge
  calc
    (n:ℝ) * (exp (-L))^2 = ∑ _i : Fin n, (exp (-L))^2 := by simp
    _ ≤ ∑ i, ‖T (u i)‖^2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [he,norm_smul,hu,Real.norm_eq_abs,abs_of_pos (exp_pos _),mul_one]
      exact pow_le_pow_left₀ (exp_pos _).le
        (Real.exp_le_exp.mpr (neg_le_neg (f i).property.2.1)) _
    _ ≤ B := hb ho

private theorem finite_gap (s : Finset ℝ) (L : ℝ) :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ d ∈ s, L < d → L+g ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,le_rfl,by simp⟩
  | @insert d s _ ih =>
    obtain ⟨g,hg,hb,hs⟩ := ih
    by_cases hd : L < d
    · refine ⟨min g (d-L),lt_min hg (sub_pos.mpr hd),(min_le_left _ _).trans hb,?_⟩
      intro e he hl
      rcases Finset.mem_insert.mp he with rfl|he
      · exact (add_le_add_right (min_le_right _ _) L).trans (by linarith)
      · exact (add_le_add_right (min_le_left _ _) L).trans (hs e he hl)
    · refine ⟨g,hg,hb,?_⟩
      intro e he hl
      rcases Finset.mem_insert.mp he with rfl|he
      · exact (hd hl).elim
      · exact hs e he hl

theorem gap (hf : ∀ L, (exponents T L).Finite) (L : ℝ) :
    ∃ g : ℝ, 0 < g ∧ ∀ d : ℝ, 0 ≤ d → L < d →
      (∃ x : H, x ≠ 0 ∧ T x = exp (-d) • x) → L+g ≤ d := by
  obtain ⟨g,hg,hb,hs⟩ := finite_gap (hf (L+1)).toFinset L
  refine ⟨g,hg,fun d hd hl he => ?_⟩
  rcases le_total d (L+1) with h|h
  · exact hs _ ((hf (L+1)).mem_toFinset.mpr ⟨hd,h,he⟩) hl
  · exact (add_le_add_right hb L).trans h

end UniqueCFT.CompactBound
end
