module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Positivity

/-! Finite uniform averages of Banach-valued samples. The product
identity permits one coordinate at a time to be compared without
assuming any joint derivative bounds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]

def avg (f : ι → E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i, f i

theorem avg_sub (f g : ι → E) : avg (fun i => f i - g i) = avg f - avg g := by
  rw [avg,avg,avg,Finset.sum_sub_distrib,smul_sub]

theorem avg_const [Nonempty ι] (z : E) : avg (fun _ : ι => z) = z := by
  have hn : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  rw [avg,Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ hn]

theorem norm_avg_le [Nonempty ι] {f : ι → E} {M : ℝ} (h : ∀ i, ‖f i‖ ≤ M) :
    ‖avg f‖ ≤ M := by
  have hn : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have hb := (norm_sum_le Finset.univ f).trans (Finset.sum_le_sum fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hb
  rw [avg,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),inv_mul_le_iff₀ hn]
  exact hb

theorem norm_avg_sub_le [Nonempty ι] {f g : ι → E} {M : ℝ} (h : ∀ i, ‖f i - g i‖ ≤ M) :
    ‖avg f - avg g‖ ≤ M := by
  rw [← avg_sub]
  exact norm_avg_le h

theorem avg_comm (f : ι → κ → E) :
    avg (fun i => avg (f i)) = avg (fun j => avg (fun i => f i j)) := by
  simp only [avg,← Finset.smul_sum]
  rw [Finset.sum_comm,smul_comm]

theorem avg_equiv (e : ι ≃ κ) (f : κ → E) : avg (fun i => f (e i)) = avg f := by
  rw [avg,avg,Fintype.card_congr e,Equiv.sum_comp]

theorem avg_prod (f : ι × κ → E) :
    avg f = avg (fun i => avg (fun j => f (i,j))) := by
  simp only [avg,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type,
    ← Finset.smul_sum,mul_inv,smul_smul]

end UniqueCFT.Rigidity.Quadrature
end
