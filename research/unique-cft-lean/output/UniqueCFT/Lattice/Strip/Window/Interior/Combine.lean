module

public import UniqueCFT.Lattice.Strip.Window.Interior.Expansion

/-! Simultaneous recovery of the linear score, the joint square and
the product-state square from the real scalar Gram limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Kosaki PulseWord.Algebra Filter
open scoped Topology Matrix.Norms.L2Operator TensorProduct ComplexConjugate

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {J K : ℕ → Type*}
    [∀ n, Fintype (J n)] [∀ n, Fintype (K n)]
    [∀ n, DecidableEq (J n)] [∀ n, DecidableEq (K n)]

theorem recover_sum (ρ : ∀ n, Matrix (J n × K n) (J n × K n) ℝ)
    (Ω : H) (u : Trial A B)
    (T : I → ∀ n, Matrix (J n × K n) (J n × K n) ℝ)
    (c : I → ℂ) (w : I → H) (z : I → H ⊗[ℂ] H)
    (a : I → ℝ) (d e : I → I → ℝ)
    (hu : u.joint Ω = ∑ i, c i • w i)
    (hr : u.reference Ω = ∑ i, conj (c i) • z i)
    (ha : ∀ i, inner ℂ Ω (w i) = (a i : ℂ))
    (hd : ∀ i j, inner ℂ (w i) (w j) = (d i j : ℂ))
    (he : ∀ i j, inner ℂ (z i) (z j) = (e i j : ℂ))
    (hb : ∀ i, BoundedTest (T i))
    (ht : ∀ i, Tendsto (fun n => (ρ n * T i n).trace) atTop (𝓝 (a i)))
    (htd : ∀ i j, Tendsto (fun n => domainPair (ρ n) (T j n) (T i n)) atTop (𝓝 (d i j)))
    (hte : ∀ i j, Tendsto (fun n => rangePair (Mutual.product (ρ n)) (T i n) (T j n))
      atTop (𝓝 (e i j))) :
    ∃ Y Z : ∀ n, Matrix (J n × K n) (J n × K n) ℝ,
      BoundedTest Y ∧ BoundedTest Z ∧
      Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
      Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
      Tendsto (fun n => rangeSquare (Mutual.product (ρ n)) (Y n) (Z n)) atTop
        (𝓝 (‖u.reference Ω‖ ^ 2)) := by
  refine ⟨_, _, combine_bounded (fun i => (c i).re) T hb,
    combine_bounded (fun i => (c i).im) T hb, ?_, ?_, ?_⟩
  · simp only [hu, inner_sum_re Ω c w a ha, trace_combine]
    exact tendsto_finsetSum _ fun i _ => (ht i).const_mul _
  · simp only [hu, norm_sum_sq c w d hd, domain_combine]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (htd i j).const_mul _
  · simp only [hr, norm_conj_sum_sq c z e he, range_combine]
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => (hte i j).const_mul _

end UniqueCFT.StripWindow.Interior
end
