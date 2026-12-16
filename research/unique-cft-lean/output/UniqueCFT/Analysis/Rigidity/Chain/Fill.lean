module

public import UniqueCFT.Analysis.Rigidity.Chain.Tile
public import UniqueCFT.Analysis.Rigidity.Chain.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted fillings of finite polygonal paths from one zero to
another. Different paths may have unrelated fillings. No pointwise
contraction or choice of a common parametrization is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter

variable {E : Type*} [NormedAddCommGroup E]

def Boundary (v : E → ℝ) (p : ℕ → E) (n : ℕ) (T : ℕ → Tile E) (m : ℕ) : Prop :=
  ∀ φ : E → E → ℝ, (∀ x y, φ y x = -φ x y) → (∀ x y, v x = 0 → v y = 0 → φ x y = 0) →
    ∑ i ∈ Finset.range n, φ (p i) (p (i+1)) = ∑ j ∈ Finset.range m, (T j).weight φ

variable [NormedSpace ℝ E]

def Fills (S : Set E) (v : E → ℝ) (C : ℝ) : Prop :=
  ∀ σ : ℝ → ℝ, Modulus σ → ∃ τ : ℝ → ℝ, Modulus τ ∧
    ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → v (p 0) = 0 → v (p n) = 0 →
      ∀ ε > (0:ℝ), ∃ (m : ℕ) (T : ℕ → Tile E),
        (∀ j < m, (T j).In S) ∧ Boundary v p n T m ∧
          ∑ j ∈ Finset.range m, (T j).mass v σ ≤
            C * ∑ i ∈ Finset.range n, cost v τ (p i) (p (i+1)) + ε

variable {S : Set E} {v : E → ℝ} {C K : ℝ} {ω : Form E}
    {A : E → E →L[ℝ] E →L[ℝ] ℝ} {σ : ℝ → ℝ}

theorem Fills.bound (h : Fills S v C) (hv : ∀ x ∈ S, 0 ≤ v x)
    (hz : ∀ x, v x = 0 → ω x = 0)
    (ha : ∀ x ∈ S, ∀ a b, |A x a b-A x b a| ≤ 2*(K*v x)*‖a‖*‖b‖)
    (hσ : Modulus σ)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ‖ω y-ω x-A x (y-x)‖ ≤ σ ‖y-x‖*‖y-x‖) :
    ∃ τ : ℝ → ℝ, Modulus τ ∧ Bound S v ω (max K 1*C) τ := by
  let B := max K 1
  have hb : 1 ≤ B := le_max_right _ _
  have hB := zero_lt_one.trans_le hb
  have hu (T : Tile E) (hT : T.In S) : |T.weight (edge ω)| ≤ B*T.mass v σ := by
    have he (y : E) (hy : y ∈ S) (hw : ‖y-T.x‖ ≤ T.side) :
        ‖ω y-ω T.x-A T.x (y-T.x)‖ ≤ σ T.side*‖y-T.x‖ :=
      (ht _ hT.1 _ hy).trans (mul_le_mul_of_nonneg_right (hσ.mono hw) (norm_nonneg _))
    refine (T.bound (ha _ hT.1) (he _ hT.2.1 (le_max_left _ _))
      (he _ hT.2.2 (le_max_right _ _))).trans ?_
    rw [Tile.mass,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg (hv _ hT.1) T.area_nonneg))
      (le_mul_of_one_le_left (T.error_nonneg hσ.nonneg) hb)
  obtain ⟨τ,hτ,hp⟩ := h σ hσ
  refine ⟨τ,hτ,?_⟩
  intro n p hs h₀ hn
  have hw (x y : E) (hx : v x = 0) (hy : v y = 0) : edge ω x y = 0 := by
    simp [edge,hz x hx,hz y hy]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m,T,hT,hb',hu'⟩ := hp n p hs h₀ hn _ (div_pos hε hB)
  rw [work,hb' (edge ω) (edge_swap ω) hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j hj => hu (T j) (hT j (Finset.mem_range.mp hj)))).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hu' hB.le).trans_eq ?_
  rw [mul_add,mul_div_cancel₀ _ hB.ne',← mul_assoc]

end UniqueCFT.Rigidity.Chain
end
