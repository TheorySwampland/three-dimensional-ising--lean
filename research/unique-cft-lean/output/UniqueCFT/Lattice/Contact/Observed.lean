module

public import UniqueCFT.Lattice.Contact.Trace

/-! The Gibbs spatial Markov property for two blocks meeting on a
prescribed boundary. All observables remain on the original spin space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

variable {V : Type*} [Fintype V] {J : V → V → ℝ}

/-- Unnormalized integral with the spins on a designated subset fixed. -/
def observed (J : V → V → ℝ) (T : Finset V) (η : ↥T → Bool) (F : (V → Bool) → ℝ) : ℝ :=
  ∑ σ, if (fun i : ↥T => σ i.val) = η then mass J 0 σ * F σ else 0

theorem sum_observed (J : V → V → ℝ) (T : Finset V) (F : (V → Bool) → ℝ) :
    ∑ η, observed J T η F = ∑ σ, mass J 0 σ * F σ := by
  unfold observed
  rw [Finset.sum_comm]
  simp

theorem observed_pos (J : V → V → ℝ) (T : Finset V) (η : ↥T → Bool) :
    0 < observed J T η (fun _ => 1) := by
  let σ : V → Bool := fun i => if h : i ∈ T then η ⟨i, h⟩ else false
  have he : (fun i : ↥T => σ i.val) = η := by funext i; simp [σ, i.property]
  apply Finset.sum_pos'
  · intro τ _
    split
    · simpa using (mass_pos J 0 τ).le
    · exact le_rfl
  · exact ⟨σ, Finset.mem_univ _, by simp [he, mass_pos]⟩

/-- The boundary spins can be used by both tests. Couplings between
strict interior and strict exterior must vanish in both orientations. -/
theorem observed_product (S T : Finset V) (hTS : T ⊆ S)
    (hcut : ∀ x ∈ S, x ∉ T → ∀ y, y ∉ S → J x y = 0 ∧ J y x = 0)
    (F G : (V → Bool) → ℝ)
    (hF : ∀ σ τ, (∀ v ∈ S, σ v = τ v) → F σ = F τ)
    (hG : ∀ σ τ, (∀ v, v ∉ S ∨ v ∈ T → σ v = τ v) → G σ = G τ)
    (η : ↥T → Bool) :
    observed J T η (fun σ => F σ * G σ) * observed J T η (fun _ => 1) =
      observed J T η F * observed J T η G := by
  let B : Finset ↥S := Finset.univ.filter fun i => i.val ∈ T
  have mem (i : ↥S) : i ∈ B ↔ i.val ∈ T := by simp [B]
  let K : ↥S → ↥S → ℝ := fun i j => J i.val j.val
  let e : Patch J K B := {
    vertex := Function.Embedding.subtype _
    internal := fun _ _ => rfl
    cut := fun i hi y hy => hcut i.val i.property (mt (mem i).mpr hi) y
      (fun h => hy ⟨⟨y, h⟩, rfl⟩) }
  let ξ (i : ↥B) := η ⟨i.val.val, (mem i.val).mp i.property⟩
  have he (σ : V → Bool) : (fun i : ↥T => σ i.val) = η ↔ e.record σ = ξ := by
    constructor
    · intro h
      funext i
      exact congrFun h ⟨i.val.val, (mem i.val).mp i.property⟩
    · intro h
      funext i
      exact congrFun h ⟨⟨i.val, hTS i.property⟩, (mem _).mpr i.property⟩
  have changeSpace (U : (V → Bool) → ℝ) : observed J T η U = e.pinned ξ U := by
    simp only [observed, Patch.pinned, he]
  have hG' : e.Exterior G := by
    intro σ τ h₁ h₂
    apply hG
    intro v hv
    rcases hv with h | h
    · apply h₁
      rintro ⟨i, rfl⟩
      exact h i.property
    · exact congrFun h₂ ⟨⟨v, hTS h⟩, (mem _).mpr h⟩
  let F' (u : ↥S → Bool) := F (fun x => if hx : x ∈ S then u ⟨x, hx⟩ else false)
  have hF' (σ : V → Bool) : F' (σ ∘ e.vertex) = F σ := by
    apply hF
    intro x hx
    simp [e, hx]
  simp only [changeSpace]
  rw [mul_comm (e.pinned ξ F)]
  simpa only [hF', mul_comm (G _)] using e.pinned_product e hG' ξ F'

end UniqueCFT.Contact
end
