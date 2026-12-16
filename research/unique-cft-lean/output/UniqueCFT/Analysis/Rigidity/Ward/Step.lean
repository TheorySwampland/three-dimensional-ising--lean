module

public import UniqueCFT.Analysis.Rigidity.Ward.Leg
public import UniqueCFT.Analysis.Rigidity.Ward.Generator
import Mathlib.Tactic.Abel

/-! Recover the equation for one marked slot from its finite-radius
commutator. The growing cutoff terms cancel exactly before taking
the limit. Only convergence of the bounded remainder is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {A : E →L[ℝ] E} {D S : F →L[ℝ] F} {J : ℝ → F →L[ℝ] F}
    {p δ : E →L[ℝ] F} {Γ : F →L[ℝ] F} {τ : ℝ} {P : ℕ → F →L[ℝ] F}

theorem Flux.step (h : Flux D J S) (τ : ℝ)
    (hP : ∀ y, Tendsto (fun k : ℕ => P k y - J (k*τ) y) atTop (𝓝 (Γ y))) (y : F) :
    Tendsto (fun k : ℕ => flow D τ (P (k+1) y) - P k (flow D τ y)) atTop
      (𝓝 (flow D τ (Γ y) - Γ (flow D τ y) + flow D τ (J τ y))) := by
  have ht := ((flow D τ).continuous.tendsto _).comp ((hP y).comp (tendsto_add_atTop_nat 1))
  refine ((ht.sub (hP (flow D τ y))).add_const (flow D τ (J τ y))).congr fun k => ?_
  change flow D τ (P (k+1) y - J (((k+1:ℕ):ℝ)*τ) y) -
    (P k (flow D τ y) - J (k*τ) (flow D τ y)) + flow D τ (J τ y) = _
  rw [Nat.cast_succ,add_mul,one_mul,add_comm _ τ,h.add,twist_apply,map_sub,map_add,
    flow_cancel']
  abel

theorem leg_step (hp : ∀ x, p (A x) = D (p x)) (h : Flux D J S)
    (hP : ∀ y, Tendsto (fun k : ℕ => P k y - J (k*τ) y) atTop (𝓝 (Γ y)))
    (hd : ∀ x, Tendsto (fun k : ℕ => flow D τ (P (k+1) (p x)) - P k (flow D τ (p x)))
      atTop (𝓝 (δ (flow A τ x) - flow D τ (δ x)))) (x : E) :
    twist A D (δ + Γ.comp p) τ x = δ x + Γ (p x) + J τ (p x) := by
  have he := tendsto_nhds_unique (hd x) (h.step τ hP (p x))
  have hy : δ (flow A τ x) + Γ (p (flow A τ x)) = flow D τ (δ x + Γ (p x) + J τ (p x)) := by
    rw [flow_intertwine hp,map_add,map_add]
    calc
      _ = (δ (flow A τ x) - flow D τ (δ x)) + flow D τ (δ x) + Γ (flow D τ (p x)) := by abel
      _ = _ := by rw [he]; abel
  rw [twist_apply,add_apply,ContinuousLinearMap.comp_apply,hy,flow_cancel]

theorem one_leg (ht : τ ≠ 0) (hA : IsNilpotent A) (hD : IsNilpotent D)
    (hp : ∀ x, p (A x) = D (p x)) (h : Flux D J S)
    (hP : ∀ y, Tendsto (fun k : ℕ => P k y - J (k*τ) y) atTop (𝓝 (Γ y)))
    (hd : ∀ x, Tendsto (fun k : ℕ => flow D τ (P (k+1) (p x)) - P k (flow D τ (p x)))
      atTop (𝓝 (δ (flow A τ x) - flow D τ (δ x)))) :
    (∀ x, δ (A x) - D (δ x) = D (Γ (p x)) - Γ (D (p x)) + S (p x)) ∧
      ∀ t x, twist A D (δ + Γ.comp p) t x = δ x + Γ (p x) + J t (p x) :=
  leg_equation ht hA hD hp h (leg_step hp h hP hd)

end UniqueCFT.Rigidity.Ward
end
