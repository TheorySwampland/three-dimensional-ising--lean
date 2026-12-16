module

public import UniqueCFT.Lattice.Mixing.Projection

/-! Conditional spin averages commute with a permutation which preserves
the observed boundary and reverses all bonds in its interior. There is
no symmetry assumption on couplings outside the window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing

variable {V B : Type*} [Fintype V] {J : V → V → ℝ} {K : B → B → ℝ}
    {T R : Finset V} {S : Finset B} {F : (V → Bool) → ℝ}

theorem Patch.project_eq_pinned (e : Patch J K S)
    (hR : ∀ v, v ∈ R ↔ ∃ i ∈ S, e.vertex i = v) (F : (V → Bool) → ℝ) (σ : V → Bool) :
    project J R F σ = e.pinned (e.record σ) F / e.pinned (e.record σ) (fun _ => 1) := by
  have he (τ : V → Bool) :
      (fun i : ↥R => τ i.val) = (fun i : ↥R => σ i.val) ↔ e.record τ = e.record σ := by
    constructor
    · intro h
      funext i
      exact congrFun h ⟨_, (hR _).mpr ⟨i.val, i.property, rfl⟩⟩
    · intro h
      funext v
      obtain ⟨i, hi, he⟩ := (hR _).mp v.property
      exact he ▸ (show τ (e.vertex i) = σ (e.vertex i) from congrFun h ⟨i, hi⟩)
  simp only [project, observed, pinned, he]

theorem mass_transpose (J : V → V → ℝ) (h : V → ℝ) (σ : V → Bool) :
    mass (fun i j => J j i) h σ = mass J h σ := by
  rw [mass, mass, hamiltonian, hamiltonian, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _

theorem project_transpose (J : V → V → ℝ) (R : Finset V) (F : (V → Bool) → ℝ) (σ : V → Bool) :
    project (fun i j => J j i) R F σ = project J R F σ := by
  simp only [project, observed, mass_transpose]

/-- A permutation can leave the rest of the graph completely unchanged.
Its only role is to identify two copies of the induced network. -/
theorem project_of_reversing (π : Equiv.Perm V)
    (hT : ∀ v, π v ∈ T ↔ v ∈ T) (hR : ∀ v, π v ∈ R ↔ v ∈ R) (hRT : R ⊆ T)
    (hcut : ∀ i ∈ T, i ∉ R → ∀ j, j ∉ T → J i j = 0 ∧ J j i = 0)
    (hrev : ∀ i ∈ T, ∀ j ∈ T, J (π i) (π j) = J j i) (hF : SpinLocal T F)
    (σ : V → Bool) :
    project J R (fun τ => F (τ ∘ π)) σ = project J R F (σ ∘ π) := by
  let S := Finset.univ.filter fun i : ↥T => i.val ∈ R
  have hs (i : ↥T) : i ∈ S ↔ i.val ∈ R := by simp [S]
  let K (i j : ↥T) := J i.val j.val
  let e : Patch J K S := {
    vertex := Function.Embedding.subtype _
    internal := fun _ _ => rfl
    cut := fun i hi v hv => hcut _ i.property (mt (hs i).mpr hi) v
      (fun h => hv ⟨⟨v, h⟩, rfl⟩) }
  let d : Patch (fun i j => J j i) K S := {
    vertex := (Function.Embedding.subtype (· ∈ T)).trans π.toEmbedding
    internal := fun i j => hrev _ j.property _ i.property
    cut := by
      intro i hi v hv
      have hv' : v ∉ T := by
        intro h
        have hv'' := (hT (π.symm v)).mp (by rwa [π.apply_symm_apply])
        exact hv ⟨⟨π.symm v, hv''⟩, π.apply_symm_apply v⟩
      exact (hcut _ ((hT _).mpr i.property)
        (mt (hR _).mp (mt (hs i).mpr hi)) v hv').symm }
  have he (v : V) : v ∈ R ↔ ∃ i ∈ S, e.vertex i = v := by
    refine ⟨fun hv => ⟨⟨v, hRT hv⟩, (hs _).mpr hv, rfl⟩, ?_⟩
    rintro ⟨i, hi, rfl⟩
    exact (hs _).mp hi
  have hd (v : V) : v ∈ R ↔ ∃ i ∈ S, d.vertex i = v := by
    constructor
    · intro h
      have h' := (hR (π.symm v)).mp (by rwa [π.apply_symm_apply])
      exact ⟨⟨π.symm v, hRT h'⟩, (hs _).mpr h', π.apply_symm_apply v⟩
    · rintro ⟨i, hi, rfl⟩
      exact (hR _).mpr ((hs _).mp hi)
  rw [← project_transpose J R (fun τ => F (τ ∘ π)), d.project_eq_pinned hd,
    e.project_eq_pinned he, div_eq_div_iff (d.pinned_pos _).ne' (e.pinned_pos _).ne']
  obtain ⟨f, rfl⟩ := hF.exists_test
  have hm := e.pinned_product d (G := fun _ => 1) (fun _ _ _ _ => rfl)
    (e.record (σ ∘ π)) f
  simp only [one_mul] at hm
  rw [mul_comm]
  exact hm.symm

end UniqueCFT.Contact
end
