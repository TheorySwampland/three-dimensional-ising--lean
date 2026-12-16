module

public import UniqueCFT.Lattice.Report.Null.Leading

/-! Coefficient by coefficient, the first nonzero layer of any
perturbed invisible reading belongs to the real invisible subspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null.Rapid

open TensorProduct
open scoped TensorProduct

variable {A S : Type} [CommRing A] [Algebra ℝ A] [AddCommGroup S] [Module ℝ S]
    {B : Base A} {P : ℕ → Module.End ℝ S}

def extend (A : Type) [CommRing A] [Algebra ℝ A] (P : ℕ → Module.End ℝ S) :
    ℕ → Module.End A (A ⊗[ℝ] S) := fun n => (P n).baseChange A

theorem Nested.extend (hP : Nested P) (A : Type) [CommRing A] [Algebra ℝ A] :
    Nested (Rapid.extend A P) := by
  intro i j hij x
  induction x using TensorProduct.inductionOn with
  | tmul a s => simp only [Rapid.extend,LinearMap.baseChange_tmul,hP i j hij]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

variable [FiniteDimensional ℝ A] {F : Rapid ℝ S}
    {Q : ℕ → Module.End A (A ⊗[ℝ] S)}

theorem extend_mem (x : A ⊗[ℝ] ↥(F.kernel P)) :
    (F.kernel P).subtype.baseChange A x ∈ (F.tensor A).kernel (extend A P) := by
  refine (F.tensor_iff A).mpr fun l => ?_
  simp only [extend,coefficient_baseChange]
  exact (coefficient l x).property

theorem graded_mem (hQ : ∀ n, B.Small 1 (Q n - extend A P n))
    {k : ℕ} {x : A ⊗[ℝ] S} (hx : x ∈ (F.tensor A).kernel Q) (hk : x ∈ B.layer _ k)
    {l : A →ₗ[ℝ] ℝ} (hl : B.annihilates (k+1) l) : coefficient l x ∈ F.kernel P := by
  have he (n : ℕ) : coefficient l (Q n x) = P n (coefficient l x) := by
    have hh := Base.coefficient_zero ((hQ n).push hk) hl
    rwa [LinearMap.sub_apply,map_sub,extend,coefficient_baseChange,sub_eq_zero] at hh
  have hh := (F.tensor_iff A).mp (show (fun n => Q n x) ∈ (F.tensor A).sequences from hx) l
  simp only [he] at hh
  exact hh

theorem lift_invisible (hP : Nested P) (hQ : Nested Q) (hq : ∀ n, B.Small 1 (Q n - extend A P n))
    (hd : (F.tensor A).Preserves Q) :
    ∃ σ : A ⊗[ℝ] ↥(F.kernel P) →ₗ[A] A ⊗[ℝ] S,
      B.Small 1 (σ - (F.kernel P).subtype.baseChange A) ∧
      (F.tensor A).kernel Q = LinearMap.range σ ∧
      ∀ x, (F.tensor A).Tends (fun n => partialSum (extend A P) Q n
        ((F.kernel P).subtype.baseChange A x)) (σ x) := by
  let ι := (F.kernel P).subtype.baseChange A
  let u := fun n => (partialSum (extend A P) Q n).comp ι
  obtain ⟨σ,hσ⟩ := (F.tensor A).linear_limit u (fun x => changes_fast (extend_mem x) hd)
  have hs : B.Small 1 (σ-ι) := fun x =>
    Base.leading (hP.extend A) hq (extend_mem x) (hσ x)
  have hn (x) : σ x ∈ (F.tensor A).kernel Q := limit_mem hQ hd (hσ x)
  exact ⟨σ,hs,Base.range_lift_real hs hn (fun _ _ hx hk _ hl => graded_mem hq hx hk hl),hσ⟩

end UniqueCFT.Report.Null.Rapid
end
