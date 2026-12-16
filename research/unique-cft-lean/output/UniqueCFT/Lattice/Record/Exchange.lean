module

public import NonGaussianQFT.Deletion.DSSGibbsMeasure

/-!
# Exact exchange of two finite spin records

Exchange the spins in a region between two replicas. A crossing edge
contributes the same sum of energies whenever either endpoint agrees.
All one-site fields cancel from the comparison, with no sign restriction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Record

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {Ω V : Type*}

/-- Weight of an event, without a normalization constant. -/
def weightSum [Fintype Ω] (w : Ω → ℝ) (A : Set Ω) : ℝ :=
  ∑ σ, if σ ∈ A then w σ else 0

theorem weightSum_nonneg [Fintype Ω] {w : Ω → ℝ} (hw : ∀ σ, 0 ≤ w σ) (A : Set Ω) :
    0 ≤ weightSum w A :=
  Finset.sum_nonneg fun σ _ => by split; exact hw σ; exact le_rfl

theorem weightSum_pos [Fintype Ω] {w : Ω → ℝ} (hw : ∀ σ, 0 < w σ)
    {A : Set Ω} (hA : A.Nonempty) : 0 < weightSum w A := by
  obtain ⟨σ, hσ⟩ := hA
  exact Finset.sum_pos' (fun τ _ => by split; exact (hw τ).le; exact le_rfl)
    ⟨σ, Finset.mem_univ _, by rw [ite_eq_left hσ]; exact hw σ⟩

theorem weightSum_relabel [Fintype Ω] {w : Ω → ℝ} (e : Equiv.Perm Ω)
    (hw : ∀ σ, w (e σ) = w σ) (A : Set Ω) :
    weightSum w (e ⁻¹' A) = weightSum w A := by
  unfold weightSum
  rw [← Equiv.sum_comp e (fun σ => if σ ∈ A then w σ else 0)]
  simp only [Set.mem_preimage, hw]

/-- Exchange the labels in a region S, leaving the complement unchanged. -/
def splice (S : Set V) (σ τ : V → Bool) (i : V) : Bool :=
  if i ∈ S then τ i else σ i

theorem splice_in {S : Set V} {i : V} (hi : i ∈ S) (σ τ : V → Bool) :
    splice S σ τ i = τ i := ite_eq_left hi

theorem splice_out {S : Set V} {i : V} (hi : i ∉ S) (σ τ : V → Bool) :
    splice S σ τ i = σ i := ite_eq_right hi

theorem splice_agree {S : Set V} {σ τ : V → Bool} {i : V} (hi : σ i = τ i) :
    splice S σ τ i = σ i := by simp [splice, hi]

@[simp] theorem splice_twice (S : Set V) (σ τ : V → Bool) :
    splice S (splice S σ τ) (splice S τ σ) = σ := by
  funext i
  by_cases hi : i ∈ S <;> simp [splice, hi]

/-- The cut only imposes agreement on one end of each crossing bond. -/
def Cut (J : V → V → ℝ) (S : Set V) (σ τ : V → Bool) : Prop :=
  ∀ i ∈ S, ∀ j ∉ S, σ i = τ i ∨ σ j = τ j ∨ (J i j = 0 ∧ J j i = 0)

theorem mass_splice [Fintype V] {J : V → V → ℝ} (g : V → ℝ)
    {S : Set V} {σ τ : V → Bool} (h : Cut J S σ τ) :
    mass J g (splice S σ τ) * mass J g (splice S τ σ) = mass J g σ * mass J g τ := by
  have hb (i j : V) :
      J i j * sgn (splice S σ τ i) * sgn (splice S σ τ j) +
      J i j * sgn (splice S τ σ i) * sgn (splice S τ σ j) =
      J i j * sgn (σ i) * sgn (σ j) + J i j * sgn (τ i) * sgn (τ j) := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · simp only [splice_in hi, splice_in hj, add_comm]
    · rcases h i hi j hj with he | he | he
      · simp [splice, hi, hj, he]
      · simp [splice, hi, hj, he, add_comm]
      · simp [he.1]
    · rcases h j hj i hi with he | he | he
      · simp [splice, hi, hj, he]
      · simp [splice, hi, hj, he, add_comm]
      · simp [he.2]
    · simp only [splice_out hi, splice_out hj]
  have hf (i : V) : g i * sgn (splice S σ τ i) + g i * sgn (splice S τ σ i) =
      g i * sgn (σ i) + g i * sgn (τ i) := by
    by_cases hi : i ∈ S <;> simp [splice, hi, add_comm]
  simp only [mass, ← Real.exp_add, hamiltonian]
  rw [add_add_add_comm, add_add_add_comm (∑ i, ∑ j, J i j * sgn (σ i) * sgn (σ j))]
  simp only [← Finset.sum_add_distrib, hb, hf]

private def exchange (S : Set V) : Equiv.Perm ((V → Bool) × (V → Bool)) where
  toFun p := (splice S p.1 p.2, splice S p.2 p.1)
  invFun p := (splice S p.1 p.2, splice S p.2 p.1)
  left_inv _ := by simp
  right_inv _ := by simp

private theorem weightSum_mul [Fintype Ω] (w : Ω → ℝ) (A B : Set Ω) :
    weightSum w A * weightSum w B = ∑ p : Ω × Ω,
      if p.1 ∈ A ∧ p.2 ∈ B then w p.1 * w p.2 else 0 := by
  rw [Fintype.sum_prod_type, weightSum, weightSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases hσ : σ ∈ A <;> by_cases hτ : τ ∈ B <;> simp [hσ, hτ]

/-- A bijective exchange of two pairs of events yields a rank-one
identity for their unnormalized Gibbs weights. -/
theorem weightSum_exchange [Fintype V] {J : V → V → ℝ} (g : V → ℝ)
    (S : Set V) {A B C D : Set (V → Bool)}
    (hf : ∀ σ ∈ A, ∀ τ ∈ B, splice S σ τ ∈ C ∧ splice S τ σ ∈ D)
    (hr : ∀ σ ∈ C, ∀ τ ∈ D, splice S σ τ ∈ A ∧ splice S τ σ ∈ B)
    (hc : ∀ σ ∈ A, ∀ τ ∈ B, Cut J S σ τ) :
    weightSum (mass J g) A * weightSum (mass J g) B =
      weightSum (mass J g) C * weightSum (mass J g) D := by
  rw [weightSum_mul, weightSum_mul, ← Equiv.sum_comp (exchange S)
    (fun p => if p.1 ∈ C ∧ p.2 ∈ D then mass J g p.1 * mass J g p.2 else 0)]
  refine Finset.sum_congr rfl ?_
  rintro ⟨σ, τ⟩ _
  have he : splice S σ τ ∈ C ∧ splice S τ σ ∈ D ↔ σ ∈ A ∧ τ ∈ B :=
    ⟨fun h => by simpa only [splice_twice] using hr _ h.1 _ h.2,
     fun h => hf _ h.1 _ h.2⟩
  simp only [exchange, Equiv.coe_fn_mk, he]
  split
  · rename_i h
    exact (mass_splice g (hc σ h.1 τ h.2)).symm
  · rfl

end UniqueCFT.Record
end
