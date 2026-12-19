module

public import StressTensor.IsingIII.Score.Sparse.Group
public import StressTensor.IsingIII.Score.Sparse.Balance
import Mathlib.Tactic.Ring

/-! A group factor integrates to one against any continuous observable
that ignores at least one of its center spins. All the other groups are
unchanged by this flip. This is exact on the critical spin space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D MeasureTheory
open StressTensor.IsingIII.Fluctuation

variable {k n : ℕ} {p x : Site} {S : ℕ → Finset Site} {F : SpinConfiguration → ℝ}

private theorem factor_erase (ν : CriticalState) (h : Layout k p S)
    (hx : x ∈ S n) (hF : Continuous F) (hi : ∀ σ, F (toggle {x} σ) = F σ) :
    (∫ σ, factor (S n) σ * F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  let G (σ : SpinConfiguration) := F σ * ∏ y ∈ (S n).erase x, bit y σ
  have hc : Continuous G := hF.mul (continuous_finsetProd _ fun y _ => continuous_bit y)
  have he (σ : SpinConfiguration) : G (toggle {x} σ) = G σ := by
    unfold G
    rw [hi]
    refine congrArg (F σ * ·) (Finset.prod_congr rfl ?_)
    intro y hy
    obtain ⟨hyx, hy'⟩ := Finset.mem_erase.mp hy
    exact bit_fixed (h.separate n n y hy' x hx (Or.inr hyx)).remote σ
  have hm (σ : SpinConfiguration) : factor (S n) σ * F σ = F σ - G σ * bit x σ := by
    rw [factor, ← Finset.prod_erase_mul _ _ hx]
    unfold G
    ring
  simp only [hm]
  have hi' : Integrable (fun σ => G σ * bit x σ) ν.val.toMeasure :=
    (hc.mul (continuous_bit x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub (hF.integrable_of_hasCompactSupport (.of_compactSpace _)) hi',
    bit_cancel ν x G hc he, sub_zero]

private theorem earlier_fixed (h : Layout k p S) (hx : x ∈ S n) (σ : SpinConfiguration) :
    weightOf S n (toggle {x} σ) = weightOf S n σ := by
  refine Finset.prod_congr rfl fun j hj => congrArg (1 - ·) (Finset.prod_congr rfl ?_)
  intro y hy
  exact bit_fixed (h.separate j n y hy x hx (Or.inl (Finset.mem_range.mp hj).ne)).remote σ

/-- A different unused spin may be selected for each group. -/
theorem Layout.erase (h : Layout k p S) (ν : CriticalState) (n : ℕ) (hF : Continuous F)
    (hi : ∀ j < n, ∃ x ∈ S j, ∀ σ, F (toggle {x} σ) = F σ) :
    (∫ σ, weightOf S n σ * F σ ∂ν.val.toMeasure) = ∫ σ, F σ ∂ν.val.toMeasure := by
  induction n with
  | zero => simp [weightOf]
  | succ n ih =>
    obtain ⟨x, hx, he⟩ := hi n (Nat.lt_succ_self n)
    have hm (σ : SpinConfiguration) :
        weightOf S (n + 1) σ * F σ = factor (S n) σ * (weightOf S n σ * F σ) := by
      simp only [weightOf, Finset.prod_range_succ]
      ring
    simp only [hm]
    refine (factor_erase ν h hx ((continuous_weightOf S n).mul hF) ?_).trans
      (ih (fun j hj => hi j (Nat.lt_succ_of_lt hj)))
    intro σ
    simp only [Pi.mul_apply, earlier_fixed h hx, he]

theorem Layout.mean (h : Layout k p S) (ν : CriticalState) (hk : 0 < k) (n : ℕ) :
    (∫ σ, weightOf S n σ ∂ν.val.toMeasure) = 1 := by
  have hs (j : ℕ) : (S j).Nonempty :=
    Finset.card_pos.mp (by rw [h.card]; omega)
  simpa using h.erase ν n (continuous_const (y := (1 : ℝ)))
    (fun j _ => (hs j).imp fun _ hy => ⟨hy, fun _ => rfl⟩)

end StressTensor.IsingIII.Score.Sparse
end
