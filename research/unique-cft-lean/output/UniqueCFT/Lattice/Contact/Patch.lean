module

public import NonGaussianQFT.Deletion.DSSGibbsMeasure
import Mathlib.Tactic.Ring

/-! Exact exchange of two copies of the same finite patch. If the
boundary spins match, the product of the two Ising weights is unchanged.
There is no positivity or geometric assumption on the exterior couplings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS

/-- An embedded finite network whose edges to the complement touch
only the designated boundary vertices. -/
structure Patch {V B : Type*} (J : V → V → ℝ) (K : B → B → ℝ) (S : Finset B) where
  vertex : B ↪ V
  internal : ∀ i j, J (vertex i) (vertex j) = K i j
  cut : ∀ i, i ∉ S → ∀ x, x ∉ Set.range vertex → J (vertex i) x = 0 ∧ J x (vertex i) = 0

namespace Patch

variable {V W B : Type*} {J : V → V → ℝ} {L : W → W → ℝ} {K : B → B → ℝ}
    {S : Finset B} (e : Patch J K S) (d : Patch L K S)

/-- Pull back just the boundary spins of a configuration. -/
def record (σ : V → Bool) (i : ↥S) : Bool := σ (e.vertex i.val)

/-- Replace every spin on the patch and retain all exterior spins. -/
def replace (σ : V → Bool) (u : B → Bool) (x : V) : Bool :=
  if hx : x ∈ Set.range e.vertex then u (Classical.choose hx) else σ x

theorem replace_inside (σ : V → Bool) (u : B → Bool) (i : B) :
    e.replace σ u (e.vertex i) = u i := by
  have hi : e.vertex i ∈ Set.range e.vertex := ⟨i, rfl⟩
  rw [replace, dite_eq_left hi, e.vertex.injective (Classical.choose_spec hi)]

theorem replace_outside (σ : V → Bool) (u : B → Bool) {x : V} (hx : x ∉ Set.range e.vertex) :
    e.replace σ u x = σ x := dite_eq_right hx

theorem record_replace (σ : V → Bool) (u : B → Bool) :
    e.record (e.replace σ u) = fun i => u i.val := by
  funext i
  exact e.replace_inside σ u i.val

def swapPair (p : (V → Bool) × (W → Bool)) : (V → Bool) × (W → Bool) :=
  (e.replace p.1 (p.2 ∘ d.vertex), d.replace p.2 (p.1 ∘ e.vertex))

theorem swapPair_involutive : Function.Involutive (e.swapPair d) := by
    intro p
    unfold swapPair
    apply Prod.ext <;> funext x
    · by_cases hx : x ∈ Set.range e.vertex
      · obtain ⟨i, rfl⟩ := hx
        simp only [replace_inside, Function.comp_apply]
      · simp only [replace_outside e _ _ hx]
    · by_cases hx : x ∈ Set.range d.vertex
      · obtain ⟨i, rfl⟩ := hx
        simp only [replace_inside, Function.comp_apply]
      · simp only [replace_outside d _ _ hx]

/-- Exchange the two patches, including their boundary spins. -/
def exchange : Equiv.Perm ((V → Bool) × (W → Bool)) :=
  ⟨e.swapPair d, e.swapPair d, e.swapPair_involutive d, e.swapPair_involutive d⟩

theorem exchange_apply (p : (V → Bool) × (W → Bool)) : e.exchange d p =
    (e.replace p.1 (p.2 ∘ d.vertex), d.replace p.2 (p.1 ∘ e.vertex)) := rfl

variable [Fintype V] [Fintype W] [Fintype B]

private theorem sum_supported {f : V → ℝ} (hf : ∀ x, x ∉ Set.range e.vertex → f x = 0) :
    ∑ x, f x = ∑ i, f (e.vertex i) := by
  rw [← Finset.sum_image e.vertex.injective.injOn]
  refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
  intro x _ hx
  refine hf x ?_
  rintro ⟨i, rfl⟩
  exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The energy change is an intrinsic quantity of the patch when the
boundary spins are kept fixed. -/
theorem energy_replace (σ : V → Bool) (u : B → Bool)
    (h : e.record σ = fun i => u i.val) :
    hamiltonian J 0 (e.replace σ u) - hamiltonian J 0 σ =
      hamiltonian K 0 u - hamiltonian K 0 (σ ∘ e.vertex) := by
  let Δ (x y : V) :=
    J x y * sgn (e.replace σ u x) * sgn (e.replace σ u y) - J x y * sgn (σ x) * sgn (σ y)
  have unchanged (i : B) (hi : i ∈ S) : e.replace σ u (e.vertex i) = σ (e.vertex i) :=
    (e.replace_inside σ u i).trans (congrFun h ⟨i, hi⟩).symm
  have vanish (x : V) (hx : x ∉ Set.range e.vertex) (y : V) :
      Δ x y = 0 ∧ Δ y x = 0 := by
    by_cases hy : y ∈ Set.range e.vertex
    · obtain ⟨i, rfl⟩ := hy
      by_cases hi : i ∈ S
      · simp [Δ, unchanged i hi, e.replace_outside σ u hx]
      · obtain ⟨h₁, h₂⟩ := e.cut i hi x hx
        simp [Δ, h₁, h₂]
    · simp [Δ, e.replace_outside σ u hx, e.replace_outside σ u hy]
  simp only [hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    ← Finset.sum_sub_distrib]
  change (∑ x, ∑ y, Δ x y) = _
  rw [e.sum_supported (f := fun x => ∑ y, Δ x y)
    (fun x hx => Finset.sum_eq_zero (fun y _ => (vanish x hx y).1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [e.sum_supported (f := Δ (e.vertex i)) (fun y hy => (vanish y hy _).2)]
  simp only [Δ, e.internal, e.replace_inside, Function.comp_apply]

theorem mass_exchange (σ : V → Bool) (τ : W → Bool) (h : e.record σ = d.record τ) :
    mass J 0 (e.replace σ (τ ∘ d.vertex)) * mass L 0 (d.replace τ (σ ∘ e.vertex)) =
      mass J 0 σ * mass L 0 τ := by
  simp only [mass, ← Real.exp_add]
  apply congrArg Real.exp
  linarith only [e.energy_replace σ (τ ∘ d.vertex) h,
    d.energy_replace τ (σ ∘ e.vertex) h.symm]

end Patch
end UniqueCFT.Contact
end
