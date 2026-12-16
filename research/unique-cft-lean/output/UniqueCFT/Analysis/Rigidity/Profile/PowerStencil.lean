module

public import UniqueCFT.Analysis.Rigidity.Profile.RadialParent
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomially weighted bounds at a prescribed decay order. The
position weight and separation weight need not coincide. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]

structure StencilWeight (b : ℕ) (ρ : Grid ι → ℝ) : Prop where
  one : ∀ z, 1 ≤ ρ z
  block : ∀ {n x y}, Block n x y → ρ x ≤ (1+(n:ℝ))*ρ y ∧ ρ y ≤ (1+(n:ℝ))*ρ x
  parent_le : ∀ z, ρ z ≤ (b:ℝ)*ρ (parent b z)

def AtPower (ρ : Grid ι → ℝ) (Q d : ℕ) (f : Grid ι → V) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ρ z^d * ‖f z‖ ≤ K*extent z^Q

variable {ρ : Grid ι → ℝ} {Q d b : ℕ} {f : Grid ι → V}
    {A K : ℝ} {x y : Grid ι}

theorem AtPower.grow (h : AtPower ρ Q d f) {P : ℕ} (hp : Q ≤ P) :
    AtPower ρ P d f := by
  obtain ⟨K,hK,hf⟩ := h
  refine ⟨K,hK,fun z => (hf z).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ?_ hp) hK)⟩
  exact le_add_of_nonneg_right (norm_nonneg _)

omit [Fintype ι] in
theorem StencilWeight.pos (h : StencilWeight b ρ) (x : Grid ι) : 0 < ρ x :=
  zero_lt_one.trans_le (h.one x)

theorem StencilWeight.transfer (h : StencilWeight b ρ)
    (hK : 0 ≤ K) (hf : ρ y^d * ‖f y‖ ≤ K*extent y^Q)
    (ha : 0 ≤ A) (hd : ρ x ≤ A * ρ y) (hx : extent y ≤ A * extent x) :
    ‖f y‖ ≤ (K*A^(d+Q))*extent x^Q / ρ x^d := by
  apply (le_div_iff₀' (pow_pos (h.pos x) d)).mpr
  have ht := pow_le_pow_left₀ (h.pos x).le hd d
  rw [mul_pow] at ht
  refine (mul_le_mul_of_nonneg_right ht (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hf (pow_nonneg ha _)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (extent_pos y).le hx Q) hK) (pow_nonneg ha _)).trans_eq ?_
  rw [pow_add,mul_pow]
  ring

variable [DecidableEq ι]

theorem AtPower.further (h : AtPower ρ Q d f) (hw : StencilWeight b ρ) (l : List ι) :
    AtPower ρ Q d (diff l f) := by
  obtain ⟨K,hK,hf⟩ := h
  let A := 1+(l.length:ℝ)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨2^l.length*(K*A^(d+Q)),by positivity,fun z => ?_⟩
  rw [← le_div_iff₀' (pow_pos (hw.pos z) d),mul_assoc (2^l.length),mul_div_assoc]
  exact diff_bound l fun y hy => hw.transfer (f := f) hK (hf y) ha
    (hw.block hy).1 (block_extent hy).2

theorem StencilWeight.long (hw : StencilWeight b ρ)
    (h : ∀ i : ι, ∃ n : ℕ, AtPower ρ Q d (diff (List.replicate n i) f)) :
    ∃ m : ℕ, ∀ l : List ι, m < l.length → AtPower ρ Q d (diff l f) := by
  choose N hN using h
  let n := ∑ i, N i
  refine ⟨Fintype.card ι*n,fun l hl => ?_⟩
  obtain ⟨i,k,hk⟩ := repeated hl
  have hi : N i ≤ n := Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  have ht := (hN i).further hw (List.replicate (n-N i) i)
  rw [← diff_append,← List.replicate_add,Nat.sub_add_cancel hi] at ht
  rw [diff_perm hk,diff_append]
  exact ht.further hw k

end UniqueCFT.Rigidity.Profile
end
