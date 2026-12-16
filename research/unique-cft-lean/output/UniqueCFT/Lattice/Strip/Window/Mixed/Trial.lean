module

public import UniqueCFT.Lattice.Strip.Window.Mixed.Recover
public import UniqueCFT.Lattice.Strip.Window.Mixed.Combine

/-! Simultaneous record-preserving real and imaginary parts for
a complex trial on two mixed endpoints of a single physical sample. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Kosaki PulseWord.Algebra Filter QFTModel.Ising3D ContinuousLinearMap
open Interior Planar Mutual Coupling Narrow
open scoped Topology Matrix.Norms.L2Operator TensorProduct Kronecker RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)
    {A L B R S T F : ℕ → Finset PlaneSite}
    {U W V Y : Set ℂ}

include r in
theorem mixed_apart (D : Records μ) (h : Disjoint (U ∪ W) (V ∪ Y)) :
    Apart (D.mixed U W) (D.mixed V Y) := by
  have h₁ := h.mono Set.subset_union_left Set.subset_union_left
  have h₂ := h.mono Set.subset_union_left Set.subset_union_right
  have h₃ := h.mono Set.subset_union_right Set.subset_union_left
  exact (((D.local_of_limit (ν := ν) r.limit).locality h₁).join_right
    (D.diagonal_local h₂)).join_left
      ((D.diagonal_local h₃.symm).symm.join_right (diagonal_apart _ _ _))

theorem bounded (D : Records μ)
    (ha : ∀ n, Disjoint (A n) (L n)) (hb : ∀ n, Disjoint (B n) (R n))
    (hS : ∀ n, A n ∪ L n = S n) (hT : ∀ n, B n ∪ R n = T n)
    (hd : ∀ n, Disjoint (S n) (T n))
    (hs : ∀ n, S n ⊆ F n) (ht : ∀ n, T n ⊆ F n) (hF : Germ.Exhausts a F)
    (hoW : IsOpen W) (hoY : IsOpen Y)
    (hcW : CurveCover (frontier W)) (hcY : CurveCover (frontier Y))
    (hdis : Disjoint (U ∪ W) (V ∪ Y))
    (hA : Single.Contains r A U) (hL : Single.Contains r S W)
    (hB : Single.Contains r B V) (hR : Single.Contains r T Y) :
    BoundedRecordTrials (fun n => split (ha n) (hS n)) (fun n => split (hb n) (hT n))
      (fun n => finiteJoint (planeLaw ν) (F n) (hd n)) (vacuum globalGerm μ.toMeasure)
      (D.mixed U W) (D.mixed V Y) := by
  have hu (X Z : Set ℂ) : D.mixed X Z = (Records.ofRealization r).mixed X Z := by
    rw [Records.mixed,Records.mixed,D.unique_of_limit (ν := ν) r.limit (Records.ofRealization r)]
  rw [hu,hu,← magnetic_vacuum]
  have hl := mixed_hull (U := U) r hoW hcW
  have hr := mixed_hull (U := V) r hoY hcY
  have hab := mixed_apart r (Records.ofRealization r) hdis
  intro u
  let G := magnetic μ
  let x := G.left u
  let y := G.right u
  let v := Single.one μ
  have hx (i : RealForm.Index u) : Nearby (generated r U W) (x i) :=
    G.nearby (hl (u.mem_left i.1)) i.2.1
  have hy (i : RealForm.Index u) : Nearby (generated r V Y) (y i) :=
    G.nearby (hr (u.mem_right i.1)) i.2.2
  choose X hkX hX heX using fun i => recover_nearby r hs hF ha hS hA hL (hx i)
  choose Z hkZ hZ heZ using fun i => recover_nearby r ht hF hb hT hB hR (hy i)
  have hc := G.commutes hab (generated_le r U W) (generated_le r V Y)
  refine recover_fixed_sum _ _ u (fun i n => X i n ⊗ₖ Z i n) _ _ (RealForm.coeff u)
    (fun i => G.lift (x i (y i v)))
    (fun i => G.lift (adjoint (x i) v) ⊗ₜ[ℂ] G.lift (adjoint (y i) v))
    (fun i => ⟪v, x i (y i v)⟫)
    (fun i j => ⟪x i (y i v),x j (y j v)⟫)
    (fun i j => ⟪adjoint (x i) v,adjoint (x j) v⟫ * ⟪adjoint (y i) v,adjoint (y j) v⟫)
    (G.joint u v) (G.reference u v) (fun _ => G.pairing _ _) (fun _ _ => G.pairing _ _)
    ?_ ?_ (fun i n => fixed_tensor (hkX i n) (hkZ i n)) ?_ ?_ ?_
  · intro i j
    rw [TensorProduct.inner_tmul,G.pairing,G.pairing,Complex.ofReal_mul]
  · intro i
    exact ⟨_,fun n => (norm_tensor_le _ _).trans
      (mul_le_mul (hX i n) (hZ i n) (norm_nonneg _) ((norm_nonneg _).trans (hX i n)))⟩
  · intro i
    exact tendsto_joint r hd hs ht hF (heX i) (heZ i)
  · intro i j
    exact tendsto_domain r hd hs ht hF (heX i) (heZ i) (heX j) (heZ j)
      ((hx i).commutes (hy i) hc) ((hx j).commutes (hy i).adj hc)
  · intro i j
    exact tendsto_range r hd hs ht hF (heX i) (heZ i) (heX j) (heZ j)

end UniqueCFT.StripWindow.Mixed
end
