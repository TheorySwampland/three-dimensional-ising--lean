module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Abel

/-! A finite-difference Killing argument. A large family of displacements
allows any finite list of points to be compared against the same two
remote points. No regularity in the base point is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Killing

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]

/-- Every finite set admits a translate contained in the given set. -/
def Thick (C : Set V) : Prop :=
  ∀ F : Set V, F.Finite → ∃ z : V, ∀ f ∈ F, z + f ∈ C

/-- The displacement is tested in the direction of the first, linear slot. -/
def Invariant (C : Set V) (L : V →ₗ[R] (V → W)) : Prop :=
  ∀ a ∈ C, ∀ x, L a (x + a) = L a x

variable {C : Set V} {L : V →ₗ[R] (V → W)}

/-- Choose two remote endpoints with prescribed difference and with
all incoming displacements in the allowed set. -/
theorem Thick.pair (hc : Thick C) (a : V) {F : Set V} (hF : F.Finite) :
    ∃ z : V, ∀ x ∈ F, z - x ∈ C ∧ z + a - x ∈ C := by
  obtain ⟨z, hz⟩ := hc _ ((hF.image (fun x => -x)).union (hF.image (fun x => a - x)))
  refine ⟨z, fun x hx => ⟨?_, ?_⟩⟩
  · rw [sub_eq_add_neg]
    exact hz _ (Or.inl ⟨x, hx, rfl⟩)
  · rw [add_sub_assoc]
    exact hz _ (Or.inr ⟨x, hx, rfl⟩)

private theorem remote_value (hl : Invariant C L) {z x : V} (hz : z - x ∈ C) :
    L z x - L x x = L z z - L x z := by
  have h := hl _ hz x
  simpa only [map_sub, Pi.sub_apply, add_sub_cancel] using h.symm

private theorem remote_difference (hl : Invariant C L) {z x a : V}
    (hz : z - x ∈ C) (ha : z + a - x ∈ C) :
    L a x = L (z + a) (z + a) - L z z + (L x z - L x (z + a)) := by
  have hu := remote_value hl hz
  have hv := remote_value hl ha
  simp only [map_add, Pi.add_apply] at hv ⊢
  calc
    L a x = (L z x + L a x - L x x) - (L z x - L x x) := by abel
    _ = _ := by rw [hu, hv]; abel

/-- On any finite test set the spatial difference equals a single
linear expression. Its auxiliary point can depend on the test set. -/
theorem Invariant.compare (hl : Invariant C L) (hc : Thick C) (a : V)
    {F : Set V} (hF : F.Finite) :
    ∃ z : V, ∀ x ∈ F, L a x - L a 0 = L x z - L x (z + a) := by
  obtain ⟨z, hz⟩ := hc.pair a (hF.insert 0)
  obtain ⟨hu, hv⟩ := hz 0 (Set.mem_insert _ _)
  have he := remote_difference hl hu hv
  simp only [map_zero, Pi.zero_apply, sub_self, add_zero] at he
  refine ⟨z, fun x hx => ?_⟩
  obtain ⟨hu', hv'⟩ := hz x (Set.mem_insert_of_mem _ hx)
  rw [remote_difference hl hu' hv', he]
  abel

/-- The arbitrary spatial dependence has become bilinear. -/
def Invariant.linearPart (hl : Invariant C L) (hc : Thick C) : V →ₗ[R] V →ₗ[R] W :=
  LinearMap.mk₂ R (fun a x => L a x - L a 0)
    (by
      intro a b x
      simp only [map_add, Pi.add_apply]
      abel)
    (by
      intro t a x
      simp only [map_smul, Pi.smul_apply, smul_sub])
    (by
      intro a x y
      obtain ⟨z, hz⟩ := hl.compare hc a (F := {x, y, x + y}) (by simp)
      rw [hz x (by simp), hz y (by simp), hz (x + y) (by simp)]
      simp only [map_add, Pi.add_apply]
      abel)
    (by
      intro t a x
      obtain ⟨z, hz⟩ := hl.compare hc a (F := {x, t • x}) (by simp)
      rw [hz x (by simp), hz (t • x) (by simp)]
      simp only [map_smul, Pi.smul_apply, smul_sub])

@[simp]
theorem Invariant.linearPart_apply (hl : Invariant C L) (hc : Thick C) (a x : V) :
    hl.linearPart hc a x = L a x - L a 0 := rfl

end UniqueCFT.Geometry.Killing
end
