module

public import UniqueCFT.Analysis.Rigidity.Velocity.StageRates
public import UniqueCFT.Analysis.Rigidity.Velocity.RateBlend
import Mathlib.Tactic.Linarith

/-! A common logarithmic profile throughout the next extension of a
configuration. A new velocity chosen on any one of its chords still
permits all subsequent extensions at the remaining depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type}
    {S : Set E} {F : E → ℝ} {C ε : ℝ} {k : ℕ} {p V : ι → E}

theorem log_refine (hC : 1 ≤ C) (hε : 0 ≤ ε)
    (h : V ∈ stage Bool S (logRule F C ε) (k+1) p) :
    ∃ u : ℝ → ℝ, Blend u C ε ∧ ∀ i, ∀ y ∈ S, ∃ v : E,
      Sum.elim V (fun _ : Unit => v) ∈
        stage Bool S (logRule F C ε) k (Sum.elim p (fun _ : Unit => y)) ∧
      ‖(v-V i)-u (Real.log ‖y-p i‖) • (y-p i)‖ ≤ 2*ε*‖y-p i‖ := by
  let A := {t : ι × S // 0 < ‖t.2.val-p t.1‖}
  let r (t : A) := Real.log ‖t.1.2.val-p t.1.1‖
  let K (t : A) := stageRates S F C ε k p V t.1.1 t.1.2.val
  have hk (t : A) : (K t).Nonempty ∧ IsCompact (K t) ∧ Convex ℝ (K t) ∧
      K t ⊆ Icc (1:ℝ) C := stageRates_regular h _ t.1.2.property
  obtain ⟨u,hu,he⟩ := Blend.select hC hε hε r K hk
    (fun a b => stageRates_pair h a.1.1 b.1.1 a.1.2.property b.1.2.property a.property b.property)
  refine ⟨u,hu,fun i y hy => ?_⟩
  rcases (norm_nonneg (y-p i)).eq_or_lt with h₀|hp
  · obtain ⟨v,hv,_⟩ := stageFiber_pair h hy hy
    refine ⟨v,hv,?_⟩
    have hz := norm_eq_zero.mp h₀.symm
    simpa only [hz,smul_zero,sub_zero,norm_zero,mul_zero] using (stageFiber_rate hv i).2
  obtain ⟨_,⟨v,hv,rfl⟩,hg⟩ := he ⟨(i,⟨y,hy⟩),hp⟩
  refine ⟨v,hv,?_⟩
  let a := rate (y-p i) (v-V i)
  let b := u (Real.log ‖y-p i‖)
  have hl : |b-a| ≤ ε := hg
  have hd : ‖a • (y-p i)-b • (y-p i)‖ ≤ ε*‖y-p i‖ := by
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hl hp.le
  have ht : ‖(v-V i)-a • (y-p i)‖ ≤ ε*‖y-p i‖ := (stageFiber_rate hv i).2
  change ‖(v-V i)-b • (y-p i)‖ ≤ _
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a • (y-p i)) _).trans
    (by linarith only [ht,hd])

end UniqueCFT.Rigidity.Velocity
end
