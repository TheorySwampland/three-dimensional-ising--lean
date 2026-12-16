module

public import UniqueCFT.Lattice.Strip.Window.Interior.Density
public import UniqueCFT.Lattice.Strip.Window.Interior.Combine
public import UniqueCFT.Lattice.Strip.Window.Interior.JointLimit
public import UniqueCFT.Lattice.Strip.Window.Single.Strong

/-! Recovery of all complex variational trials by real square-root
matrix tests. Each real coordinate is recovered on the same volume
sequence. Local commutation is passed through the finite-vector
closure before multiplying the recovered coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Kosaki PulseWord.Algebra Filter QFTModel.Ising3D ContinuousLinearMap
open scoped Topology Matrix.Norms.L2Operator TensorProduct Kronecker RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {S T V : ℕ → Finset PlaneSite} (h : ∀ n, Disjoint (S n) (T n))
    (hs : ∀ n, S n ⊆ V n) (ht : ∀ n, T n ⊆ V n) (hV : Germ.Exhausts a V)
    {U W : Set ℂ} {A B : VonNeumannAlgebra H}

include hs ht hV in
theorem recover (F : RealForm (Single.Plane μ) H)
    (hu : Single.Contains r S U) (hw : Single.Contains r T W)
    (hab : Apart A B) (ha : A ≤ F.hull (Single.Generated r U))
    (hb : B ≤ F.hull (Single.Generated r W))
    (hl : Single.Generated r U ≤ F.restriction A)
    (hr : Single.Generated r W ≤ F.restriction B) :
    RecoversBounded (fun n => Mutual.finiteJoint (planeLaw ν) (V n) (h n))
      (F.lift (Single.one μ)) A B := by
  intro u
  let x := F.left u
  let y := F.right u
  let v := Single.one μ
  have hx (i : RealForm.Index u) : Nearby (Single.Generated r U) (x i) :=
    F.nearby (ha (u.mem_left i.1)) i.2.1
  have hy (i : RealForm.Index u) : Nearby (Single.Generated r W) (y i) :=
    F.nearby (hb (u.mem_right i.1)) i.2.2
  choose X hX heX using fun i => Single.strong_closure r hs hV hu (x := x i) (hx i)
  choose Y hY heY using fun i => Single.strong_closure r ht hV hw (x := y i) (hy i)
  have hc := F.commutes hab hl hr
  refine recover_sum _ _ u (fun i n => X i n ⊗ₖ Y i n) (RealForm.coeff u)
    (fun i => F.lift (x i (y i v)))
    (fun i => F.lift (adjoint (x i) v) ⊗ₜ[ℂ] F.lift (adjoint (y i) v))
    (fun i => ⟪v, x i (y i v)⟫)
    (fun i j => ⟪x i (y i v),x j (y j v)⟫)
    (fun i j => ⟪adjoint (x i) v,adjoint (x j) v⟫ * ⟪adjoint (y i) v,adjoint (y j) v⟫)
    (F.joint u v) (F.reference u v) (fun _ => F.pairing _ _) (fun _ _ => F.pairing _ _)
    ?_ ?_ ?_ ?_ ?_
  · intro i j
    rw [TensorProduct.inner_tmul, F.pairing, F.pairing, Complex.ofReal_mul]
  · intro i
    exact ⟨_,fun n => (norm_tensor_le _ _).trans
      (mul_le_mul (hX i n) (hY i n) (norm_nonneg _) ((norm_nonneg _).trans (hX i n)))⟩
  · intro i
    exact tendsto_joint r h hs ht hV (heX i) (heY i)
  · intro i j
    exact tendsto_domain r h hs ht hV (heX i) (heY i) (heX j) (heY j)
      ((hx i).commutes (hy i) hc) ((hx j).commutes (hy i).adj hc)
  · intro i j
    exact tendsto_range r h hs ht hV (heX i) (heY i) (heX j) (heY j)

end UniqueCFT.StripWindow.Interior
end
