module

public import UniqueCFT.Lattice.Mirror.Outer
public import UniqueCFT.Lattice.Mirror.Single
public import UniqueCFT.Lattice.Mirror.Cover.Surface
public import UniqueCFT.Lattice.Mixing.Symmetry
public import UniqueCFT.Lattice.Mixing.Moment

/-! Projection to a concentric separating shell preserves the symmetry
of a mirror-odd observable, including any spin-flip parity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

open Grid Mixing IsingI.Harnack

/-- Reflection preserves the full Gibbs law. -/
theorem mass_reflect (M : FoldedGraph V E) (hm : Splits M) (σ : V → Bool) :
    DSS.mass (coupling M.full) 0 (σ ∘ M.flip) = DSS.mass (coupling M.full) 0 σ := by
  have he : (σ ∘ M.flip) ∘ M.flip = σ := by funext x; simp [M.invol]
  rw [← Wiring.couplingOn_univ, ← Wiring.fieldWeight_eq_mass, ← weight_eq, weight,
    weight, hm, hm σ, he, add_comm]

/-- The involution of spin configurations induced by a site mirror. -/
def reflectSpin (M : FoldedGraph V E) : (V → Bool) ≃ (V → Bool) :=
  Function.Involutive.toPerm (fun σ => σ ∘ M.flip)
    (by intro σ; funext x; simp [M.invol])

theorem project_reflect (M : FoldedGraph V E) (hm : Splits M) (T : Finset V)
    (ht : ∀ x ∈ T, M.flip x ∈ T) (F : (V → Bool) → ℝ)
    (ho : ∀ σ, F (σ ∘ M.flip) = -F σ) (σ : V → Bool) :
    project (coupling M.full) T F (σ ∘ M.flip) = -project (coupling M.full) T F σ := by
  have he (σ τ : V → Bool) :
      (∀ v ∈ T, reflectSpin M σ v = reflectSpin M τ v) ↔ (∀ v ∈ T, σ v = τ v) := by
    change (∀ v ∈ T, σ (M.flip v) = τ (M.flip v)) ↔ _
    exact ⟨fun h x hx => by simpa only [M.invol] using h _ (ht _ hx), fun h x hx => h _ (ht x hx)⟩
  have hf (τ : V → Bool) : F (reflectSpin M τ) = (-1 : ℝ) * F τ :=
    (ho τ).trans (neg_one_mul _).symm
  exact (project_equiv (coupling M.full) T F (reflectSpin M) (mass_reflect M hm) he hf σ).trans
    (neg_one_mul _)

variable {N s : ℕ}

/-- A fixed boundary value of a local predictor uses only the shell. -/
theorem project_onShell (J : ↥(box N) → ↥(box N) → ℝ) (s : ℕ)
    (F : (↥(box N) → Bool) → ℝ) :
    OnShell s (project J (surface (box N) 0 s) F) := by
  intro σ τ h
  exact project_local J _ F σ τ fun x hx => h x (by simpa using (mem_surface.mp hx).symm)

theorem project_odd (i : Fin 3) (s : ℕ) (F : (↥(box N) → Bool) → ℝ)
    (ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) (σ : ↥(box N) → Bool) :
    project (coupling (graph (box N))) (surface (box N) 0 s) F (σ ∘ (foldedBox N i).flip) =
      -project (coupling (graph (box N))) (surface (box N) 0 s) F σ := by
  exact project_reflect (foldedBox N i) (splits_foldedBox N i) _ (fun x hx => by
    simpa only [mem_surface, sub_zero, foldedBox_flip_val, mirror_radius] using hx) F ho σ

/-- The shell estimate for unit-bounded tests. The additional spin
symmetry is required only when the second crossing is used. -/
def ShellBound (N : ℕ) (i : Fin 3) (s t : ℕ) (evenSpin : Bool) (cost : ℝ) : Prop :=
  ∀ F H : (↥(box N) → Bool) → ℝ, (∀ σ, |F σ| ≤ 1) → (∀ σ, |H σ| ≤ 1) →
    OnShell s F → OnShell t H → (∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ) →
    (evenSpin = true → ∀ σ, F (fun x => !(σ x)) = F σ) →
    |DSS.average (coupling (graph (box N))) 0 (fun σ => F σ * H σ)| ≤ cost

private theorem unit_scale {a b : ℝ} (h : |a| ≤ b) : |a / b| ≤ 1 := by
  rw [abs_div]
  rcases (abs_nonneg a).trans h |>.eq_or_lt with h₀ | h₀
  · simp [← h₀]
  · rw [abs_of_pos h₀, div_le_one h₀]
    exact h

private theorem undo_scale {a b : ℝ} (h : |a| ≤ b) : b * (a / b) = a := by
  by_cases hb : b = 0
  · have ha := abs_nonpos_iff.mp (hb ▸ h : |a| ≤ 0)
    simp [ha]
  exact mul_div_cancel₀ _ hb

/-- Removing the unit bounds is valid even if one of the two norms is
zero. This is convenient for boundary predictors of centered tests. -/
theorem ShellBound.scale {i : Fin 3} {t : ℕ} {evenSpin : Bool} {cost : ℝ}
    (h : ShellBound N i s t evenSpin cost)
    {F H : (↥(box N) → Bool) → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ σ, |F σ| ≤ a) (hh : ∀ σ, |H σ| ≤ b) (lf : OnShell s F) (lh : OnShell t H)
    (ho : ∀ σ, F (σ ∘ (foldedBox N i).flip) = -F σ)
    (he : evenSpin = true → ∀ σ, F (fun x => !(σ x)) = F σ) :
    |DSS.average (coupling (graph (box N))) 0 (fun σ => F σ * H σ)| ≤ cost * a * b := by
  have hu := h (fun σ => F σ / a) (fun σ => H σ / b)
    (fun σ => unit_scale (hf σ)) (fun σ => unit_scale (hh σ))
    (fun σ τ h => congrArg (· / a) (lf σ τ h)) (fun σ τ h => congrArg (· / b) (lh σ τ h))
    (fun σ => by rw [ho, neg_div]) (fun e σ => by rw [he e])
  let J := IsingI.Harnack.coupling (graph (box N))
  have heq : DSS.average J 0 (fun σ => F σ * H σ) =
      a * b * DSS.average J 0 (fun σ => F σ / a * (H σ / b)) := by
    rw [DSS.average, DSS.average, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mul_left_comm (a * b), mul_mul_mul_comm a b, undo_scale (hf σ), undo_scale (hh σ)]
  rw [heq, abs_mul, abs_of_nonneg (mul_nonneg ha hb), mul_assoc cost, mul_comm cost]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg ha hb)

end UniqueCFT.Mirror
end
