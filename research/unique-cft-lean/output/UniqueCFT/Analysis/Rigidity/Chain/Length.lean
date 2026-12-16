module

public import UniqueCFT.Analysis.Rigidity.Chain.Side

/-! A continuous measure of edge length can replace the Euclidean
norm on the moving edges. This permits polyhedral lengths tested
only in the active directions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set

variable {E : Type*} [NormedAddCommGroup E]

structure Length (E : Type*) [NormedAddCommGroup E] where
  value : E → ℝ
  continuous : Continuous value
  factor : ℝ
  pos : 0 < factor
  lower : ∀ x, ‖x‖ ≤ value x
  upper : ∀ x, value x ≤ factor*‖x‖

def Length.norm (E : Type*) [NormedAddCommGroup E] : Length E :=
  ⟨fun x => ‖x‖, continuous_norm,1,one_pos,fun _ => le_rfl,fun _ => by rw [one_mul]⟩

variable {S : Set E} {v : E → ℝ} {C : ℝ}

def SizedAdvance (S : Set E) (v : E → ℝ) (C : ℝ) (L : Length E)
    (h : ℝ) (n : ℕ) (p q : ℕ → E) : Prop :=
  (∀ i ≤ n, q i ∈ S ∧ ‖q i‖ ≤ (1-h*7/16)*‖p i‖ ∧ v (q i) ≤ v (p i) ∧
    ‖q i-p i‖ ≤ h*C*‖p i‖) ∧
  ∀ i < n, L.value (q (i+1)-q i) ≤ (1+h*9/32)*L.value (p (i+1)-p i)

def SizedStep (S : Set E) (v : E → ℝ) (C : ℝ) (L : Length E) : Prop :=
  ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) →
    ∀ h : ℝ, 0 < h → h ≤ 1/8 → ∃ q : ℕ → E, SizedAdvance S v C L h n p q

def Length.cost (L : Length E) (v : E → ℝ) (σ : ℝ → ℝ) (x y : E) :=
  (‖x‖+‖y‖)*(v x+v y+σ (L.value (y-x)))*L.value (y-x)

theorem Length.nonneg (L : Length E) (x : E) : 0 ≤ L.value x :=
  (norm_nonneg _).trans (L.lower x)

theorem Length.cost_nonneg (L : Length E) {σ : ℝ → ℝ}
    {x y : E} (hσ : Modulus σ) (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    0 ≤ L.cost v σ x y :=
  mul_nonneg (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (add_nonneg (add_nonneg hx hy) (hσ.nonneg _))) (L.nonneg _)

theorem Length.cost_le (L : Length E) {σ : ℝ → ℝ}
    {x y : E} (hσ : Modulus σ) (hx : 0 ≤ v x) (hy : 0 ≤ v y) :
    Chain.cost v σ x y ≤ L.cost v σ x y := by
  have hu := L.lower (y-x)
  have hh := add_le_add_right (hσ.mono hu) (v x+v y)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hh (add_nonneg (norm_nonneg _) (norm_nonneg _)))
    hu (norm_nonneg _) (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (add_nonneg (add_nonneg hx hy) (hσ.nonneg _)))

end UniqueCFT.Rigidity.Chain
end
