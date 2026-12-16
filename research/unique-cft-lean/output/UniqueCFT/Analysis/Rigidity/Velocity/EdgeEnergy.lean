module

public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeSeparator
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A configuration that cannot be made strictly shorter on every
pair minimizes a weighted sum of squared edge lengths. All weight
is carried by edges attaining their bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set Finset

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] {S : ι → Set E} {r : ι → ι → ℝ} {w : ι → E}

def energy (p : ι → ι → ℝ) (w : ι → E) :=
  ∑ i,∑ j,p i j * ‖w i-w j‖^2

omit [InnerProductSpace ℝ E] in
private theorem symmetric_energy (p : ι × ι → ℝ) (w : ι → E) :
    energy (fun i j => p (i,j)+p (j,i)) w =
      2*∑ a,p a * ‖w a.1-w a.2‖^2 := by
  simp only [energy,add_mul,sum_add_distrib,Fintype.sum_prod_type,two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [norm_sub_rev]

theorem energy_weights (hs : ∀ i, Convex ℝ (S i)) (hw : ∀ i, w i ∈ S i)
    (h : ∀ i j, ‖w i-w j‖^2 ≤ r i j) (hr : ∀ i j, r i j = r j i)
    (hl : ¬∃ z : ι → E, (∀ i,z i ∈ S i) ∧ ∀ i j, ‖z i-z j‖^2 < r i j) :
    ∃ p : ι → ι → ℝ, (∀ i j, 0 ≤ p i j) ∧ (∀ i j, p i j = p j i) ∧
      (∑ i,∑ j,p i j) = 2 ∧ (∀ i j, 0 < p i j → ‖w i-w j‖^2 = r i j) ∧
      ∀ z : ι → E, (∀ i,z i ∈ S i) → energy p w ≤ energy p z := by
  let f (z : ι → E) (a : ι × ι) := ‖z a.1-z a.2‖^2 - r a.1 a.2
  let A : Set (ι × ι → ℝ) :=
    {b | ∃ z : ι → E, (∀ i,z i ∈ S i) ∧ ∀ a, f z a ≤ b a}
  have ha : Convex ℝ A := by
    rintro B ⟨u,hu,hB⟩ C ⟨v,hv,hC⟩ s t h₁ h₂ he
    refine ⟨s • u+t • v,fun i => hs i (hu i) (hv i) h₁ h₂ he,fun a => ?_⟩
    have hd := ((convexOn_norm (convex_univ (𝕜 := ℝ) (E := E))).pow
      (fun _ _ => norm_nonneg _) 2).2 (mem_univ (u a.1-u a.2))
      (mem_univ (v a.1-v a.2)) h₁ h₂ he
    simp only [Pi.pow_apply,smul_eq_mul] at hd
    have hx := mul_le_mul_of_nonneg_left (hB a) h₁
    have hy := mul_le_mul_of_nonneg_left (hC a) h₂
    unfold f at hx hy ⊢
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [add_sub_add_comm,← smul_sub,← smul_sub]
    linarith only [hx,hy,hd,congrArg (fun z => z*r a.1 a.2) he]
  have hz : 0 ∈ A := ⟨w,hw,fun a => sub_nonpos.mpr (h _ _)⟩
  have ht (b) (hb : b ∈ A) : ¬∀ a,b a < 0 := by
    obtain ⟨z,hz,hf⟩ := hb
    exact fun h' => hl ⟨z,hz,fun i j => sub_neg.mp ((hf (i,j)).trans_lt (h' _))⟩
  obtain ⟨p,hp,hp',hp''⟩ := separator ha hz ht
  have hmin (z) (hz : ∀ i,z i ∈ S i) := hp'' (f z) ⟨z,hz,fun _ => le_rfl⟩
  have hle (a : ι × ι) (_ : a ∈ (univ : Finset (ι × ι))) : p a*f w a ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hp a) (sub_nonpos.mpr (h _ _))
  have hzero := le_antisymm (sum_nonpos hle) (hmin w hw)
  have hactive (a : ι × ι) (hp₀ : 0 < p a) : ‖w a.1-w a.2‖^2 = r a.1 a.2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp
      ((sum_eq_zero_iff_of_nonpos hle).mp hzero a (mem_univ a))).resolve_left hp₀.ne')
  refine ⟨fun i j => p (i,j)+p (j,i),fun _ _ => add_nonneg (hp _) (hp _),
    fun i j => add_comm _ _,?_,?_,?_⟩
  · simp only [sum_add_distrib]
    rw [Fintype.sum_prod_type] at hp'
    rw [hp',sum_comm,hp']
    norm_num
  · intro i j hij
    rcases lt_or_ge 0 (p (i,j)) with hi|hi
    · exact hactive (i,j) hi
    rw [norm_sub_rev,hr i j]
    exact hactive (j,i) (by linarith only [hi,hij])
  intro z hz
  have hpos : (∑ a,p a*f w a) ≤ ∑ a,p a*f z a := hzero.trans_le (hmin z hz)
  simp only [f,mul_sub,sum_sub_distrib] at hpos
  rw [symmetric_energy,symmetric_energy]
  linarith only [hpos]

end UniqueCFT.Rigidity.Velocity.Edge
end
