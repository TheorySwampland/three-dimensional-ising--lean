module

public import UniqueCFT.Analysis.Rigidity.Profile.PowerStencil
public import UniqueCFT.Analysis.Rigidity.Profile.Refine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On a fine cell, the cost of replacing one difference by the
coarse difference is controlled at the same weighted order. The
separation loss under the parent map cancels against the factor from
refining the difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ρ : Grid ι → ℝ} {Q d b : ℕ} {f : Grid ι → V}
    {C : V ≃L[ℝ] V} {l : List ι}

omit [Fintype ι] in
theorem diff_equiv (C : V ≃L[ℝ] V) (l : List ι) (f : Grid ι → V) (z : Grid ι) :
    diff l (fun x => C (f x)) z = C (diff l f z) := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih => rw [diff_cons,diff_cons,ih,ih,map_sub]

theorem StencilWeight.refine_error (hw : StencilWeight b ρ) (hb : 2 ≤ b)
    (hd : AtPower ρ Q d (drift b C f))
    (hh : ∀ i, AtPower ρ Q d (diff (i::l) f)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ y, 8 ≤ extent y →
      ρ y^d * ‖diff l f y - ((b:ℝ)^l.length)⁻¹ • C (diff l f (parent b y))‖ ≤
        D * extent y^Q := by
  obtain ⟨K,hK,hk⟩ := hd
  choose L hL hl using hh
  let T := ∑ i, L i
  have ht : 0 ≤ T := Finset.sum_nonneg fun _ _ => hL _
  let A := (1+(b:ℝ))*(1+width b l:ℝ)
  let B := (b:ℝ)*(1+l.length:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  let M := T*A^(d+Q)
  let N := K*B^(d+Q)
  have hm : 0 ≤ M := by unfold M; positivity
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨2*(Fintype.card ι : ℝ)*(width b l*M)+2^l.length*N,by positivity,fun y hy => ?_⟩
  let x := parent b y
  have hxy := parent_block hb y
  have hx : extent x ≤ extent y := add_le_add_right (parent_small hb y hy).le 1
  have hp := pow_pos (hw.pos y) d
  have he := pow_pos (extent_pos y) Q
  let S := extent y^Q / ρ y^d
  have hs : 0 ≤ S := div_nonneg he.le hp.le
  have h₁ (i : ι) (z : Grid ι) (hz : Block (width b l) (b • x) z) :
      ‖diff (i::l) f z‖ ≤ M*S := by
    have hi : L i ≤ T := Finset.single_le_sum (f := L) (fun j _ => hL j) (Finset.mem_univ i)
    have hv := (hl i z).trans (mul_le_mul_of_nonneg_right hi (pow_nonneg (extent_pos z).le Q))
    have hu : ρ y ≤ A * ρ z := by
      rw [show A = (1+(b:ℝ))*(1+width b l:ℝ) from rfl,mul_assoc]
      exact (hw.block hxy).2.trans
        (mul_le_mul_of_nonneg_left (hw.block hz).1 (by positivity))
    have hu' : extent z ≤ A * extent y := by
      rw [show A = (1+(b:ℝ))*(1+width b l:ℝ) from rfl,mul_comm (1+(b:ℝ)),mul_assoc]
      exact (block_extent hz).2.trans
        (mul_le_mul_of_nonneg_left (block_extent hxy).1 (by positivity))
    unfold M S
    rw [← mul_div_assoc]
    exact hw.transfer (f := diff (i::l) f) ht hv ha hu hu'
  have h₂ (z : Grid ι) (hz : Block l.length x z) :
      ‖f (b • z) - C (f z)‖ ≤ N*S := by
    have hu : ρ y ≤ B * ρ z := by
      unfold B
      rw [mul_assoc]
      exact (hw.parent_le y).trans
        (mul_le_mul_of_nonneg_left (hw.block hz).1 (by positivity))
    have hu' : extent z ≤ B * extent y := by
      unfold B
      rw [mul_assoc]
      exact ((block_extent hz).2.trans (mul_le_mul_of_nonneg_left hx (by positivity))).trans
        (le_mul_of_one_le_left (by positivity) (base_one hb).le)
    unfold N S
    rw [← mul_div_assoc]
    exact hw.transfer (f := drift b C f) hK (hk z) hB hu hu'
  have hv := refinement (f := f) (g := fun z => C (f z)) l (by omega : 0 < b) hxy
    (mul_nonneg hm hs) (mul_nonneg hn hs) h₁ h₂
  rw [diff_equiv] at hv
  rw [← le_div_iff₀' hp,mul_div_assoc]
  exact hv.trans_eq (by unfold S; ring)

end UniqueCFT.Rigidity.Profile
end
