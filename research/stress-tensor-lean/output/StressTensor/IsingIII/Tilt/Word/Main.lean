module

public import StressTensor.IsingIII.Tilt.Basic
public import StressTensor.IsingIII.RealTime.Candidate.Joint

/-! A single real Lorentz transformation of an ordered joint word.
Only the scalar coefficients are multiplied commutatively. The field
operators retain their original order on the common invariant domain. -/

@[expose] public section
namespace StressTensor.IsingIII.Tilt

open QFTInfra.Foundation QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open RealTime.Candidate (Window restrictUnitary properMatrix)
open scoped InnerProductSpace

#check @Fin.consEquiv
#check @Equiv.sum_comp
#check @RealTime.Candidate.restrictUnitary
#check @JointField.Represents
#check @Transforms

private theorem ordered_step {D : Type*} [AddCommGroup D] [Module ℂ D] {n : ℕ}
    (X : Fin (n+1) → Module.End ℂ D) (x : D) :
    (List.ofFn X).prod x = X 0 ((List.ofFn (fun i : Fin n => X i.succ)).prod x) := by
  rw [List.ofFn_succ, List.prod_cons]
  rfl

/-- Expand the product on the common domain. The empty word has a
single empty choice, and a slot with no choices gives an empty sum. -/
private theorem ordered_expand {D : Type*} [AddCommGroup D] [Module ℂ D]
    (P : Module.End ℂ D) (x : D) {n : ℕ} {m : Fin n → ℕ}
    (X : Fin n → Module.End ℂ D) (Y : ∀ i, Fin (m i) → Module.End ℂ D)
    (d : ∀ i, Fin (m i) → ℂ)
    (h : ∀ i ξ, P (X i ξ) = ∑ b, d i b • Y i b (P ξ)) :
    P ((List.ofFn X).prod x) = ∑ a : ∀ i, Fin (m i), (∏ i, d i (a i)) •
      (List.ofFn (fun i => Y i (a i))).prod (P x) := by
  induction n with
  | zero =>
    let a : ∀ i : Fin 0, Fin (m i) := fun i => Fin.elim0 i
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp
    intro b _ hb
    exact (hb (by funext i; exact Fin.elim0 i)).elim
  | succ n ih =>
    have ht := ih (m := fun i => m i.succ) (fun i => X i.succ)
      (fun i => Y i.succ) (fun i => d i.succ) (fun i => h i.succ)
    rw [ordered_step, h 0]
    simp_rw [ht]
    rw [← Equiv.sum_comp (Fin.consEquiv (fun i : Fin (n+1) => Fin (m i))),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_smul, smul_smul, Fin.consEquiv_apply, Fin.prod_univ_succ,
      ordered_step, Fin.cons_zero, Fin.cons_succ]

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {U : H ≃ₗᵢ[ℂ] H}

private theorem product_reading (hr : J.Represents W) {n : ℕ} (l : Fin n → Λ)
    (f : Fin n → Window) (u : Test 2 n) (hu : ∀ x, u x = ∏ i, f i (x i)) :
    W n l u = ⟪J.vacuum.val, ((List.ofFn fun i => J.act (l i) (f i)).prod J.vacuum).val⟫_ℂ := by
  rw [hr n l f u hu, JointField.wordVector, JointField.vector, JointField.word, List.map_ofFn]
  rfl

/-- Slotwise finite-component covariance implies the joint distribution
identity for every compact product and its inverse Lorentz pullback. -/
theorem word_covariant (hr : J.Represents W) (hp : J.Preserves U)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Minkowski.IsProperOrthochronous A)
    {n : ℕ} {l : Fin n → Λ} {m : Fin n → ℕ}
    {k : ∀ i, Fin (m i) → Λ} {d : ∀ i, Fin (m i) → ℂ}
    (hc : ∀ i, Transforms J U A (l i) (k i) (d i)) (u v : Test 2 n)
    (hu : RealTime.Candidate.CompactProduct u)
    (hv : ∀ x, v x = u (fun i => (Minkowski.metricAdjoint A).mulVec (x i))) :
    W n l u = ∑ a : ∀ i, Fin (m i), (∏ i, d i (a i)) * W n (fun i => k i (a i)) v := by
  obtain ⟨φ, _, hφ⟩ := hu
  let f : Fin n → Window := fun i => JointField.complexify (φ i)
  let g : Fin n → Window := fun i =>
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (lorentzInvCLEquiv (properMatrix A hA)) (f i)
  have hu' : ∀ x, u x = ∏ i, f i (x i) := hφ
  have hv' : ∀ x, v x = ∏ i, g i (x i) := by
    intro x
    rw [hv, hu']
    rfl
  let P := restrictUnitary hp
  let X := fun i => J.act (l i) (f i)
  let Y := fun i (b : Fin (m i)) => J.act (k i b) (g i)
  have he (i : Fin n) (ξ : J.domain) :
      P (X i ξ) = ∑ b, d i b • Y i b (P ξ) := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul]
    exact hc i (f i) (g i) (fun _ => rfl) ξ (P ξ) rfl
  have hΩ : P J.vacuum = J.vacuum := Subtype.ext hp.vacuum
  have hx := ordered_expand P J.vacuum X Y d he
  rw [hΩ] at hx
  let e : J.domain →ₗ[ℂ] ℂ := (innerSL ℂ J.vacuum.val).toLinearMap.comp J.domain.subtype
  have hinv (ξ : J.domain) : e ξ = e (P ξ) := by
    change ⟪J.vacuum.val, ξ.val⟫_ℂ = ⟪J.vacuum.val, U ξ.val⟫_ℂ
    simpa only [hp.vacuum] using (U.inner_map_map J.vacuum.val ξ.val).symm
  have hl : W n l u = e ((List.ofFn X).prod J.vacuum) := product_reading hr l f u hu'
  have ha (a : ∀ i, Fin (m i)) : W n (fun i => k i (a i)) v =
      e ((List.ofFn fun i => Y i (a i)).prod J.vacuum) :=
    product_reading hr (fun i => k i (a i)) g v hv'
  rw [hl, hinv, hx]
  simp only [map_sum, map_smul, smul_eq_mul, ha]

set_option pp.proofs true in
#check @word_covariant
#print axioms word_covariant

end StressTensor.IsingIII.Tilt
