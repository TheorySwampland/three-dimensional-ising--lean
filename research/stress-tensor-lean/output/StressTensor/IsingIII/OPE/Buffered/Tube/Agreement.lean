module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Boundary
import IsingI.Cluster

/-! Comparison of two common-domain reconstructions in the same space.
A magnetic prefix can be moved to the first vector of the inner product.
All remaining comparisons take place on real magnetic words. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open scoped InnerProductSpace

variable {n m : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Λ : Type*} {Γ : Type*} {J : JointField 2 H Λ} {K : JointField 2 H Γ}
    {W : JointDistribution 2 Λ} {V : JointDistribution 2 Γ}

private theorem joint_eq_of_real (A B : Test 2 n →L[ℂ] ℂ)
    (h : ∀ (f : Fin n → RealTest) (F : Test 2 n),
      (∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) → A F = B F) : A = B := by
  apply ContinuousLinearMap.ext
  intro F
  apply sub_eq_zero.mp
  change F ∈ LinearMap.ker (A - B).toLinearMap
  refine (ContinuousLinearMap.isClosed_ker (A - B)).closure_subset_iff.mpr ?_
    (IsingI.schwartzTensorDensity n F)
  apply Submodule.span_le.mpr
  rintro G ⟨g,hg⟩
  exact sub_eq_zero.mpr (h g G hg)

private theorem represent_real (hW : J.Represents W) (l : Fin n → Λ)
    (f : Fin n → RealTest) (F : Test 2 n) (hF : ∀ x, F x = ((∏ i, f i (x i) : ℝ) : ℂ)) :
    W n l F = ⟪J.vacuum.val, J.vector (List.ofFn fun i =>
      (l i, JointField.complexify (f i)))⟫_ℂ := by
  refine hW n l (fun i => JointField.complexify (f i)) F ?_
  intro x
  rw [hF x, Complex.ofReal_prod]
  rfl

/-- The empty magnetic word also identifies the two vacua. -/
theorem magnetic_agreement (hW : J.Represents W) (hV : K.Represents V) {σ : Λ} {ρ : Γ}
    (hs : ∀ v : List RealTest, J.vector (v.map fun g => (σ, JointField.complexify g)) =
      K.vector (v.map fun g => (ρ, JointField.complexify g))) (n : ℕ) :
    W n (fun _ => σ) = V n (fun _ => ρ) := by
  have h0 : J.vacuum.val = K.vacuum.val := by
    simpa only [List.map_nil, JointField.vector, JointField.word, List.prod_nil,
      one_apply_eq_self] using hs []
  refine joint_eq_of_real _ _ fun f F hF => ?_
  rw [represent_real hW _ f F hF, represent_real hV _ f F hF, h0]
  have hw := hs (List.ofFn f)
  rw [List.map_ofFn, List.map_ofFn] at hw
  exact congrArg (fun w => ⟪K.vacuum.val, w⟫_ℂ) hw

private theorem real_conjugate (f : RealTest) :
    JointField.conjugate (JointField.complexify f) = JointField.complexify f :=
  SchwartzMap.ext fun x => Complex.conj_ofReal (f x)

private theorem magnetic_prefix (hJ : J.IsRegular) {σ : Λ} (hσ : J.adjoint σ = σ)
    (v : List RealTest) (w : List (JointField.Letter 2 Λ)) :
    ⟪J.vacuum.val, J.vector (v.map (fun g => (σ, JointField.complexify g)) ++ w)⟫_ℂ =
      ⟪J.vector (v.reverse.map fun g => (σ, JointField.complexify g)), J.vector w⟫_ℂ := by
  induction v using List.reverseRecOn generalizing w with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.nil_append, JointField.vector,
      JointField.word, List.prod_nil, one_apply_eq_self]
  | append_singleton v f ih =>
    simp only [List.map_append, List.map_cons, List.map_nil, List.reverse_append,
      List.reverse_singleton, List.append_assoc, List.singleton_append]
    rw [ih]
    have ha := hJ.adjoint σ (JointField.complexify f)
      (J.word (v.reverse.map fun g => (σ, JointField.complexify g)) J.vacuum)
      (J.word w J.vacuum)
    rw [hσ, real_conjugate] at ha
    simp only [JointField.vector, JointField.word, List.map_cons, List.prod_cons,
      mul_apply_eq_comp]
    exact ha.symm

private theorem letters_append (l : Fin n → Λ) (k : Fin m → Λ) (f : Fin (n+m) → RealTest) :
    (List.ofFn fun i => (Fin.append l k i, JointField.complexify (f i))) =
      (List.ofFn fun i => (l i, JointField.complexify (f (i.castAdd m)))) ++
      (List.ofFn fun j => (k j, JointField.complexify (f (j.natAdd n)))) := by
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  cases i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]

/-- A single distinguished insertion at any position is determined by
its action on magnetic words and the common magnetic word vectors. -/
theorem single_agreement (hJ : J.IsRegular) (hW : J.Represents W)
    (hK : K.IsRegular) (hV : K.Represents V) {σ : Λ} {ρ : Γ} {t : Λ} {u : Γ}
    (hσ : J.adjoint σ = σ) (hρ : K.adjoint ρ = ρ)
    (hs : ∀ v : List RealTest, J.vector (v.map fun g => (σ, JointField.complexify g)) =
      K.vector (v.map fun g => (ρ, JointField.complexify g)))
    (ht : ∀ (f : SchwartzMap (Point 2) ℂ) (v : List RealTest),
      J.vector ((t,f) :: v.map (fun g => (σ, JointField.complexify g))) =
      K.vector ((u,f) :: v.map (fun g => (ρ, JointField.complexify g)))) (n m : ℕ) :
    W (n + (1+m)) (Fin.append (fun _ : Fin n => σ)
      (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin m => σ))) =
    V (n + (1+m)) (Fin.append (fun _ : Fin n => ρ)
      (Fin.append (fun _ : Fin 1 => u) (fun _ : Fin m => ρ))) := by
  refine joint_eq_of_real _ _ fun f F hF => ?_
  rw [represent_real hW _ f F hF, represent_real hV _ f F hF]
  let a := List.ofFn fun i : Fin n => f (i.castAdd (1+m))
  let b := List.ofFn fun j : Fin m => f ((j.natAdd 1).natAdd n)
  let r := JointField.complexify (f (((0 : Fin 1).castAdd m).natAdd n))
  have he := (magnetic_prefix hJ hσ a
    ((t,r) :: b.map (fun g => (σ, JointField.complexify g)))).trans
    ((congrArg₂ (fun x y : H => ⟪x,y⟫_ℂ) (hs a.reverse) (ht r b)).trans
      (magnetic_prefix hK hρ a
        ((u,r) :: b.map (fun g => (ρ, JointField.complexify g)))).symm)
  simpa only [letters_append, List.ofFn_succ, List.ofFn_zero, List.singleton_append,
    a, b, r, List.map_ofFn, Function.comp_def] using he

#check @magnetic_agreement
#print axioms magnetic_agreement
#check @single_agreement
#print axioms single_agreement

end StressTensor.IsingIII.OPE.Buffered.Tube
