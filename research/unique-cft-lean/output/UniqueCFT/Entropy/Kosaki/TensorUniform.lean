module

public import UniqueCFT.Entropy.Kosaki.Tensor
public import UniqueCFT.Entropy.Kosaki.Kaplansky.Density

/-! Uniform finite real tensor tests for a bicommutant.
The algebra here consists literally of finite sums. Its elements
therefore give a common list of factors for an operator, its adjoint,
and all prescribed test vectors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.TensorModel

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
    (M : TensorModel E F) {A B : StarSubalgebra ℝ (E →L[ℝ] E)} {x : F →L[ℝ] F}

omit [CompleteSpace E] in
theorem act_scalar (r : ℝ) :
    M.act (algebraMap ℝ (E →L[ℝ] E) r) 1 = algebraMap ℝ (F →L[ℝ] F) r := by
  apply M.ext_act
  intro u v
  rw [act_pair, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    smul_apply, smul_apply, one_apply_eq_self, one_apply_eq_self, one_apply_eq_self,
    M.smul_left]

def algebraic (A B : StarSubalgebra ℝ (E →L[ℝ] E)) : StarSubalgebra ℝ (F →L[ℝ] F) where
  carrier := {y | ∃ (ι : Type) (_ : Fintype ι) (a b : ι → E →L[ℝ] E),
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∑ i, M.act (a i) (b i)) = y}
  algebraMap_mem' r := by
    refine ⟨Unit, inferInstance, fun _ => algebraMap _ _ r, fun _ => 1,
      fun _ => A.algebraMap_mem _, fun _ => one_mem _, ?_⟩
    simpa using M.act_scalar r
  add_mem' := by
    rintro _ _ ⟨ι, _, a, b, ha, hb, rfl⟩ ⟨κ, _, c, d, hc, hd, rfl⟩
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, ?_, ?_, ?_⟩
    · rintro (i | i)
      · exact ha i
      · exact hc i
    · rintro (i | i)
      · exact hb i
      · exact hd i
    · rw [Fintype.sum_sum_type]
      rfl
  mul_mem' := by
    rintro _ _ ⟨ι, _, a, b, ha, hb, rfl⟩ ⟨κ, _, c, d, hc, hd, rfl⟩
    refine ⟨ι × κ, inferInstance, fun i => a i.1 * c i.2, fun i => b i.1 * d i.2,
      fun i => mul_mem (ha _) (hc _), fun i => mul_mem (hb _) (hd _), ?_⟩
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, act_mul]
  star_mem' := by
    rintro _ ⟨ι, hι, a, b, ha, hb, rfl⟩
    refine ⟨ι, hι, fun i => star (a i), fun i => star (b i),
      fun i => star_mem (ha _), fun i => star_mem (hb _), ?_⟩
    simp only [star_sum, act_star]

theorem act_mem {a b : E →L[ℝ] E} (ha : a ∈ A) (hb : b ∈ B) :
    M.act a b ∈ M.algebraic A B := by
  exact ⟨Unit, inferInstance, fun _ => a, fun _ => b, fun _ => ha, fun _ => hb, by simp⟩

theorem exists_uniform (hx : x ∈ (Set.image2 M.act (A : Set (E →L[ℝ] E))
    (B : Set (E →L[ℝ] E))).centralizer.centralizer)
    (w : Finset F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (a b : Fin n → E →L[ℝ] E), (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧
      ‖∑ i, M.act (a i) (b i)‖ ≤ ‖x‖ + 1 ∧ ∀ v ∈ w,
        dist (x v) ((∑ i, M.act (a i) (b i)) v) < ε ∧
        dist (star x v) (star (∑ i, M.act (a i) (b i)) v) < ε := by
  have he : Set.image2 M.act (A : Set (E →L[ℝ] E)) (B : Set (E →L[ℝ] E)) ⊆
      (M.algebraic A B : Set (F →L[ℝ] F)) := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact M.act_mem ha hb
  obtain ⟨_, ⟨ι, _, a, b, ha, hb, rfl⟩, hn, hw⟩ :=
    Kaplansky.exists_bounded (S := M.algebraic A B)
      (Set.centralizer_subset (Set.centralizer_subset he) hx)
      (lt_add_of_pos_right _ one_pos) w hε
  let e := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, a ∘ e, b ∘ e, fun i => ha _, fun i => hb _, ?_⟩
  rw [show (∑ i, M.act ((a ∘ e) i) ((b ∘ e) i)) = ∑ i, M.act (a i) (b i) from
    e.sum_comp (fun i => M.act (a i) (b i))]
  exact ⟨hn.le, hw⟩

end UniqueCFT.Entropy.Kosaki.TensorModel
end
