module

public import UniqueCFT.Lattice.Record.Exchange
public import UniqueCFT.Lattice.Mirror.Action
public import UniqueCFT.Lattice.ExternalField.PinnedAverage
public import IsingI.Harnack.Graph
import IsingI.Wired.Local
import UniqueCFT.Lattice.Wiring.Connection

/-!
# Reflection at a fixed plane configuration

In a finite free cube, fixing the entire zero-time plane makes the two
half-boxes independent and identically distributed after reflection.
The identity is expressed directly in unnormalized Boltzmann sums.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid DSS
open UniqueCFT.Mixing
open scoped Classical

/-- Locality and agreement for an event fixing all spins of a separator. -/
structure FixedOn {V : Type*} (P : Finset V) (F : Set (V → Bool)) : Prop where
  isLocal : EventLocal P F
  agree : ∀ σ ∈ F, ∀ τ ∈ F, ∀ i ∈ P, σ i = τ i

/-- Conditional independence by exchanging the positive side of a cut. -/
theorem separated_weight {V : Type*} [Fintype V] {J : V → V → ℝ} (g : V → ℝ)
    {P S : Finset V} (hPS : Disjoint P S)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, j ∉ P → J i j = 0 ∧ J j i = 0)
    {F A B : Set (V → Bool)} (hF : FixedOn P F)
    (hA : EventLocal S A) (hB : ∀ σ τ, (∀ i ∉ S, σ i = τ i) → (σ ∈ B ↔ τ ∈ B)) :
    weightSum (mass J g) (F ∩ A) * weightSum (mass J g) (F ∩ B) =
      weightSum (mass J g) F * weightSum (mass J g) ((F ∩ A) ∩ B) := by
  have he (σ τ : V → Bool) : splice S σ τ ∈ F ↔ σ ∈ F :=
    hF.isLocal _ _ fun _ hi => splice_out (Finset.disjoint_left.mp hPS hi) _ _
  have ha (σ τ : V → Bool) : splice S σ τ ∈ A ↔ τ ∈ A :=
    hA _ _ fun _ hi => splice_in hi _ _
  have hb (σ τ : V → Bool) : splice S σ τ ∈ B ↔ σ ∈ B :=
    hB _ _ fun _ hi => splice_out hi _ _
  apply weightSum_exchange g (S : Set V)
  · intro σ hσ τ hτ
    exact ⟨(he _ _).mpr hσ.1, ⟨(he _ _).mpr hτ.1, (ha _ _).mpr hσ.2⟩, (hb _ _).mpr hτ.2⟩
  · intro σ hσ τ hτ
    exact ⟨⟨(he _ _).mpr hσ, (ha _ _).mpr hτ.1.2⟩,
      (he _ _).mpr hτ.1.1, (hb _ _).mpr hτ.2⟩
  · intro σ hσ τ hτ i hi j hj
    by_cases hp : j ∈ P
    · exact Or.inr (Or.inl (hF.agree σ hσ.1 τ hτ.1 j hp))
    · exact Or.inr (Or.inr (hcut i hi j hj hp))

abbrev boxJ (n : ℕ) := IsingI.Harnack.coupling (graph (box n))
abbrev upper (n : ℕ) := (foldedBox n 0).side
abbrev plane (n : ℕ) := (foldedBox n 0).plane
abbrev boxWeight (n : ℕ) := mass (boxJ n) 0

/-- Reflect a spin configuration in the zero-time plane. -/
def reverse (n : ℕ) : Equiv.Perm (BoxConfig n) where
  toFun σ := σ ∘ (foldedBox n 0).flip
  invFun σ := σ ∘ (foldedBox n 0).flip
  left_inv σ := funext fun i => congrArg σ ((foldedBox n 0).invol i)
  right_inv σ := funext fun i => congrArg σ ((foldedBox n 0).invol i)

variable {n : ℕ}

theorem boxWeight_action (σ : BoxConfig n) :
    boxWeight n σ = Mirror.weight (graph (box n)) Finset.univ σ := by
  rw [Mirror.weight_eq, Wiring.fieldWeight_eq_mass, Wiring.couplingOn_univ]

theorem reverse_weight (σ : BoxConfig n) : boxWeight n (reverse n σ) = boxWeight n σ := by
  have he : (reverse n σ) ∘ (foldedBox n 0).flip = σ :=
    funext fun i => congrArg σ ((foldedBox n 0).invol i)
  rw [boxWeight_action, boxWeight_action, Mirror.weight, Mirror.weight]
  apply congrArg Real.exp
  have h := Mirror.splits_foldedBox n 0
  rw [← foldedBox_full n 0, h, h σ, he, add_comm]
  rfl

/-- Nearest-neighbor edges cross from the positive half to its complement
only at a zero-time site. -/
theorem upper_cut (i : ↥(box n)) (hi : i ∈ upper n) (j : ↥(box n))
    (hj : j ∉ upper n) (hp : j ∉ plane n) :
    boxJ n i j = 0 ∧ boxJ n j i = 0 := by
  simp only [upper, plane, foldedBox_mem_side, foldedBox_mem_plane] at hi hj hp
  unfold boxJ
  rw [IsingI.grid_coupling_eq_wall]
  constructor <;> apply Finset.sum_eq_zero <;> intro d hd <;> apply ite_eq_right <;> intro h
  all_goals
    have ht := congrFun h 0
    simp only [Pi.add_apply, Pi.single_apply] at ht
    split at ht <;> omega

theorem weightSum_congr {Ω : Type*} (a b : Fintype Ω) :
    @weightSum Ω a = @weightSum Ω b := by rw [Subsingleton.elim a b]

/-- The upper and lower records need not prescribe the same pattern.
A repeated record gives the exact square identity for the amplitudes. -/
theorem reflected_weight {F A B : Set (BoxConfig n)} (hF : FixedOn (plane n) F)
    (hA : EventLocal (upper n) A) (hB : EventLocal (upper n) B) :
    weightSum (boxWeight n) (F ∩ A) * weightSum (boxWeight n) (F ∩ B) =
      weightSum (boxWeight n) F *
        weightSum (boxWeight n) ((F ∩ A) ∩ (reverse n ⁻¹' B)) := by
  have he : reverse n ⁻¹' F = F := by
    ext σ
    exact hF.isLocal _ _ fun i hi => congrArg σ ((foldedBox n 0).fixed i hi)
  have hr := weightSum_relabel (reverse n) reverse_weight (F ∩ B)
  rw [Set.preimage_inter, he] at hr
  rw [← hr]
  have main := separated_weight (J := boxJ n) 0 (P := plane n) (S := upper n)
    (B := reverse n ⁻¹' B) (foldedBox n 0).disjoint.symm upper_cut hF hA
    (fun σ τ h => hB (reverse n σ) (reverse n τ) fun i hi => h _ ((foldedBox n 0).opposite i hi))
  rw [weightSum_congr _ (inferInstance : Fintype (BoxConfig n))] at main
  exact main

end UniqueCFT.Record
end
