module

public import UniqueCFT.Lattice.Strip.Window.Interior.Combine
public import UniqueCFT.Lattice.PlaneRecordAlignment
public import UniqueCFT.Entropy.MatrixWord

/-! The two finite record projections are preserved under taking
Kronecker products, finite linear combinations and real coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Kosaki Mutual PulseWord.Algebra Filter Interior
open scoped Topology Matrix.Norms.L2Operator TensorProduct ComplexConjugate Kronecker

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {J K : ℕ → Type*}
    [∀ n, Fintype (J n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (J n)] [∀ n, DecidableEq (K n)]

theorem fixed_tensor {U V S T L R : Type*} [DecidableEq L] [DecidableEq R]
    {e : U ≃ S × L} {f : V ≃ T × R} {X : Matrix U U ℝ} {Y : Matrix V V ℝ}
    (hx : readOn e X = X) (hy : readOn f Y = Y) :
    readPair e f (X ⊗ₖ Y) = X ⊗ₖ Y := by
  simpa only [one_smul,hx,hy] using readPair_smul_product e f 1 X Y

theorem fixed_combine {U V S T L R : Type*} [DecidableEq L] [DecidableEq R]
    {e : U ≃ S × L} {f : V ≃ T × R} (r : I → ℝ)
    (Y : I → Matrix (U × V) (U × V) ℝ) (hy : ∀ i, readPair e f (Y i) = Y i) :
    readPair e f (combine r Y) = combine r Y := by
  classical
  unfold combine
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    ext ⟨i,k⟩ ⟨j,l⟩
    simp [readPair_apply]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    unfold readPair at ih hy ⊢
    rw [readOn_add,readOn_smul,ih,hy]

variable {S T' L R : ℕ → Type*} [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]

theorem recover_fixed_sum (ρ : ∀ n, Matrix (J n × K n) (J n × K n) ℝ)
    (Ω : H) (u : Trial A B)
    (T : I → ∀ n, Matrix (J n × K n) (J n × K n) ℝ)
    (k : ∀ n, J n ≃ S n × L n) (l : ∀ n, K n ≃ T' n × R n)
    (c : I → ℂ) (w : I → H) (z : I → H ⊗[ℂ] H)
    (a : I → ℝ) (d e : I → I → ℝ)
    (hu : u.joint Ω = ∑ i, c i • w i)
    (hr : u.reference Ω = ∑ i, conj (c i) • z i)
    (ha : ∀ i, inner ℂ Ω (w i) = (a i : ℂ))
    (hd : ∀ i j, inner ℂ (w i) (w j) = (d i j : ℂ))
    (he : ∀ i j, inner ℂ (z i) (z j) = (e i j : ℂ))
    (hb : ∀ i, BoundedTest (T i))
    (hf : ∀ i n, readPair (k n) (l n) (T i n) = T i n)
    (ht : ∀ i, Tendsto (fun n => (ρ n * T i n).trace) atTop (𝓝 (a i)))
    (htd : ∀ i j, Tendsto (fun n => domainPair (ρ n) (T j n) (T i n)) atTop (𝓝 (d i j)))
    (hte : ∀ i j, Tendsto (fun n => rangePair (Mutual.product (ρ n)) (T i n) (T j n))
      atTop (𝓝 (e i j))) :
    ∃ Y Z : ∀ n, Matrix (J n × K n) (J n × K n) ℝ,
      BoundedTest Y ∧ BoundedTest Z ∧
      (∀ n, readPair (k n) (l n) (Y n) = Y n) ∧
      (∀ n, readPair (k n) (l n) (Z n) = Z n) ∧
      Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
      Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
      Tendsto (fun n => rangeSquare (Mutual.product (ρ n)) (Y n) (Z n)) atTop
        (𝓝 (‖u.reference Ω‖ ^ 2)) := by
  refine ⟨_, _, combine_bounded (fun i => (c i).re) T hb,
    combine_bounded (fun i => (c i).im) T hb,
    fun n => fixed_combine _ _ (fun i => hf i n),
    fun n => fixed_combine _ _ (fun i => hf i n), ?_, ?_, ?_⟩
  · simp only [hu, inner_sum_re Ω c w a ha, trace_combine]
    exact tendsto_finsetSum _ fun i _ => (ht i).const_mul _
  · simp only [hu, norm_sum_sq c w d hd, domain_combine]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (htd i j).const_mul _
  · simp only [hr, norm_conj_sum_sq c z e he, range_combine]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hte i j).const_mul _

end UniqueCFT.StripWindow.Mixed
end

