module

public import UniqueCFT.Analysis.Rigidity.Arc.Coefficient

/-! The constants and all jet tests form one system of linear
equations in the coefficients of the unknown matrix. Each equation
reads a finite set of coefficients, even though the family of local
algebra maps at a fixed order need not be finite. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc.Formal

open MvPowerSeries

variable {k σ : Type} [Field k]

abbrev Index (σ : Type) := σ × σ × (σ →₀ ℕ)

/-- A prescribed constant entry or a skew entry after a fixed jet substitution. -/
inductive Equation (f : σ → MvPowerSeries σ k) where
  | base (i j : σ)
  | test (n : ℕ) (φ : MvPowerSeries σ k →ₐ[k] Jet k n) (hl : IsLocalHom φ)
    (hf : ∀ i, φ (f i) = 0) (i j : σ)

variable {f : σ → MvPowerSeries σ k}

def degree : Equation f → ℕ
  | .base _ _ => 0
  | .test n _ _ _ _ _ => n

def target (a : σ → σ → k) : (e : Equation f) → Jet k (degree e)
  | .base i j => algebraMap k (Jet k 0) (a i j)
  | .test _ _ _ _ _ _ => 0

def entry (i j : σ) : (Index σ → k) →ₗ[k] MvPowerSeries σ k where
  toFun x d := x (i,j,d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype σ] (D : σ → σ → MvPowerSeries σ k)

def product (i j : σ) : (Index σ → k) →ₗ[k] MvPowerSeries σ k :=
  ∑ l, (LinearMap.mulRight k (D l j)).comp (entry i l)

theorem product_apply (i j : σ) (x : Index σ → k) :
    product D i j x = ∑ l, entry i l x * D l j := by
  rw [product,LinearMap.sum_apply]
  rfl

def equation : (e : Equation f) → (Index σ → k) →ₗ[k] Jet k (degree e)
  | .base i j => (Algebra.linearMap k (Jet k 0)).comp ((coeff 0).comp (entry i j))
  | .test _ φ _ _ i j => φ.toLinearMap.comp (product D i j - product D j i)

theorem test_apply {n : ℕ} (φ : MvPowerSeries σ k →ₐ[k] Jet k n)
    (hl : IsLocalHom φ) (hf : ∀ i, φ (f i) = 0) (i j : σ) (x : Index σ → k) :
    equation D (.test n φ hl hf i j) x =
      φ ((∑ l, entry i l x * D l j) - ∑ l, entry j l x * D l i) := by
  rw [← product_apply,← product_apply]
  rfl

theorem finite (e : Equation f) :
    ∃ s : Finset (Index σ), ∀ x : Index σ → k, (∀ i ∈ s, x i = 0) → equation D e x = 0 := by
  classical
  cases e with
  | base i j =>
    refine ⟨{(i,j,0)},?_⟩
    intro x hx
    change algebraMap k (Jet k 0) (x (i,j,0)) = 0
    rw [hx _ (Finset.mem_singleton_self _),map_zero]
  | test n φ hl hf i j =>
    refine ⟨Finset.univ ×ˢ (Finset.univ ×ˢ Jet.box σ n),?_⟩
    intro x hx
    have he (u v : σ) : φ (entry u v x) = 0 := by
      refine Jet.finite_reading φ hl _ fun d hd => hx (u,v,d) ?_
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _,hd⟩⟩
    rw [test_apply]
    simp only [map_sub,map_sum,map_mul,he,zero_mul,Finset.sum_const_zero,sub_zero]
    rfl

end UniqueCFT.Rigidity.Arc.Formal
end
