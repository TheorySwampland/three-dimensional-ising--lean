module

public import UniqueCFT.Lattice.Contact.Patch
public import NonGaussianQFT.Deletion.DSSInfluence
import NonGaussianQFT.Deletion.DSSVariation

/-! Conditioning on a complete boundary pattern separates an external
spin from an arbitrary local test. The local factor can be computed in
any finite ambient network with the same patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact.Patch

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
variable {V W B : Type*} [Fintype V] [Fintype W]
    {J : V → V → ℝ} {L : W → W → ℝ} {K : B → B → ℝ}
    {S : Finset B} (e : Patch J K S) (d : Patch L K S)

/-- An unnormalized integral with a fixed boundary pattern. -/
def pinned (η : ↥S → Bool) (F : (V → Bool) → ℝ) : ℝ :=
  ∑ σ, if e.record σ = η then mass J 0 σ * F σ else 0

theorem pinned_pos (η : ↥S → Bool) : 0 < e.pinned η (fun _ => 1) := by
  let u (i : B) := if hi : i ∈ S then η ⟨i, hi⟩ else false
  let σ := e.replace (fun _ => false) u
  have he : e.record σ = η := by
    unfold σ
    rw [record_replace]
    funext i
    simp [u, i.property]
  apply Finset.sum_pos'
  · intro τ _
    split
    · simpa using (mass_pos J 0 τ).le
    · exact le_rfl
  · exact ⟨σ, Finset.mem_univ _, by simp [he, mass_pos]⟩

theorem sum_pinned (F : (V → Bool) → ℝ) :
    ∑ η, e.pinned η F = ∑ σ, mass J 0 σ * F σ := by
  unfold pinned
  rw [Finset.sum_comm]
  simp

theorem sum_pinned_one : ∑ η, e.pinned η (fun _ => 1) = part J 0 := by
  rw [sum_pinned]
  simp [part]

variable [Fintype B]

/-- The exterior test can use both the boundary and the complement. -/
def Exterior (G : (V → Bool) → ℝ) : Prop :=
  ∀ σ τ, (∀ x, x ∉ Set.range e.vertex → σ x = τ x) → e.record σ = e.record τ → G σ = G τ

/-- The swap identity before normalizing either conditional law. -/
theorem pinned_product {G : (V → Bool) → ℝ} (hG : e.Exterior G)
    (η : ↥S → Bool) (F : (B → Bool) → ℝ) :
    e.pinned η (fun σ => G σ * F (σ ∘ e.vertex)) * d.pinned η (fun _ => 1) =
    e.pinned η (fun σ => G σ) * d.pinned η (fun τ => F (τ ∘ d.vertex)) := by
  unfold pinned
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type',
    ← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (e.exchange d)
  rintro ⟨σ, τ⟩
  simp only [exchange_apply, record_replace, Function.comp_apply]
  have he : (fun i : ↥S => σ (e.vertex i.val)) = e.record σ := rfl
  have hd : (fun i : ↥S => τ (d.vertex i.val)) = d.record τ := rfl
  have hu : d.replace τ (σ ∘ e.vertex) ∘ d.vertex = σ ∘ e.vertex := by
    funext i
    exact d.replace_inside _ _ _
  rw [he, hd, hu]
  by_cases hσ : e.record σ = η
  · by_cases hτ : d.record τ = η
    · rw [ite_eq_left hσ, ite_eq_left hτ, ite_eq_left hτ, ite_eq_left hσ]
      have heq : G (e.replace σ (τ ∘ d.vertex)) = G σ :=
        hG _ _ (fun _ hx => e.replace_outside _ _ hx)
          ((e.record_replace _ _).trans (hτ.trans hσ.symm))
      rw [heq]
      have hm := e.mass_exchange d σ τ (hσ.trans hτ.symm)
      linear_combination -G σ * F (σ ∘ e.vertex) * hm
    · simp [hτ]
  · simp [hσ]

/-- The swap identity before normalizing either conditional law. -/
theorem pinned_exchange {x : V} (hx : x ∉ Set.range e.vertex)
    (η : ↥S → Bool) (F : (B → Bool) → ℝ) :
    e.pinned η (fun σ => sgn (σ x) * F (σ ∘ e.vertex)) * d.pinned η (fun _ => 1) =
    e.pinned η (fun σ => sgn (σ x)) * d.pinned η (fun τ => F (τ ∘ d.vertex)) :=
  e.pinned_product d (G := fun σ => sgn (σ x))
    (fun _ _ h _ => congrArg sgn (h _ hx)) η F

/-- A bound on each conditional factor bounds their unconditioned product. -/
theorem average_bound {x : V} (hx : x ∉ Set.range e.vertex)
    (F : (B → Bool) → ℝ) {M A : ℝ}
    (hM : ∀ η, |e.pinned η (fun σ => sgn (σ x))| ≤ M * e.pinned η (fun _ => 1))
    (hA : ∀ η, |d.pinned η (fun τ => F (τ ∘ d.vertex))| ≤ A * d.pinned η (fun _ => 1)) :
    |average J 0 (fun σ => sgn (σ x) * F (σ ∘ e.vertex))| ≤ M * A := by
  rw [average, abs_div, abs_of_pos (part_pos J 0), div_le_iff₀ (part_pos J 0),
    ← e.sum_pinned, ← e.sum_pinned_one, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun η _ => ?_
  apply (mul_le_mul_iff_left₀ (d.pinned_pos η)).mp
  rw [← abs_of_pos (d.pinned_pos η), ← abs_mul, pinned_exchange e d hx, abs_mul,
    abs_of_pos (d.pinned_pos η)]
  exact (mul_le_mul (hM η) (hA η) (abs_nonneg _) ((abs_nonneg _).trans (hM η))).trans_eq
    (by ring)

/-- A central difference on the common patch, paired with the outside spin. -/
theorem correlation_difference {x : V} (hx : x ∉ Set.range e.vertex) (i j : B) {M A : ℝ}
    (hM : ∀ η, |e.pinned η (fun σ => sgn (σ x))| ≤ M * e.pinned η (fun _ => 1))
    (hA : ∀ η, |d.pinned η (fun τ => sgn (τ (d.vertex i)) - sgn (τ (d.vertex j)))| ≤
      A * d.pinned η (fun _ => 1)) :
    |correlation J 0 x (e.vertex i) - correlation J 0 x (e.vertex j)| ≤ M * A := by
  simpa only [Function.comp_apply, mul_sub, average_sub, correlation] using
    e.average_bound d hx (fun u => sgn (u i) - sgn (u j)) hM hA

end UniqueCFT.Contact.Patch
end
