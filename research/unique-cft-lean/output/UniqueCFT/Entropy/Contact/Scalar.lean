module

public import UniqueCFT.Entropy.Kosaki.TrialLimit
public import UniqueCFT.Entropy.Record.Test
import Mathlib.Tactic.Linarith

/-! A product state admits outer localization into any pair of
algebras. Only a real scalar test survives. This includes a pair
with an empty observed component. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Matrix Mutual PulseWord.Algebra Filter Set
open scoped Topology Matrix.Norms.L2Operator TensorProduct

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℝ}

theorem abs_trace_state_mul_le (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    (X : Matrix ι ι ℝ) : |(ρ * X).trace| ≤ ‖X‖ := by
  let D := SSA.Resolution.spectral hρ
  have hv : ∑ j, D.val j = 1 := by
    simpa only [Matrix.mul_one,D.left,Matrix.one_apply_eq,mul_one,hr] using (D.trace_mul 1).symm
  rw [D.trace_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, D.val j * ‖X‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hu : ∑ i, D.U i j ^ 2 = 1 := by
        simpa only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq,← sq] using
          congrArg (fun M => M j j) D.left
      rw [abs_mul,abs_of_nonneg (D.nonneg j)]
      apply mul_le_mul_of_nonneg_left _ (D.nonneg j)
      have he := abs_trace_outer_mul_le (a := fun i => D.U i j) (b := fun i => D.U i j) hu hu X
      rw [trace_mul_comm,mul_vecMulVec,trace_vecMulVec,dotProduct_comm] at he
      rw [Matrix.mul_assoc]
      exact he
    _ = ‖X‖ := by rw [← Finset.sum_mul,hv,one_mul]

theorem trace_sq_le_pairs (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (X : Matrix ι ι ℝ) :
    (ρ * X).trace ^ 2 ≤ domainPair ρ X X ∧ (ρ * X).trace ^ 2 ≤ rangePair ρ X X := by
  let t := (ρ * X).trace
  have hd := domain_minorant hρ X (t • 1) 0
  have hs := range_minorant hρ X (t • 1) 0
  simp only [domainSquare,rangeSquare,domainPair,rangePair,transpose_smul,transpose_one,
    transpose_zero,mul_zero,trace_zero,add_zero,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,trace_smul,smul_eq_mul,hr,mul_one,t] at hd hs
  unfold domainPair rangePair
  constructor <;> linarith only [hd,hs]

end

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

theorem scalar_trialClosure (hΩ : ‖Ω‖ = 1) (x : ℝ) :
    TrialClosure Ω A B x (x^2) (x^2) := by
  let u := Trial.scalar A B x
  have he : u.joint Ω = (x : ℂ) • Ω := by
    unfold u Trial.joint Trial.scalar
    rw [Fin.sum_univ_one]
    rfl
  have hr : u.reference Ω = ((x : ℂ) • Ω) ⊗ₜ[ℂ] Ω := by
    unfold u Trial.reference Trial.scalar
    rw [Fin.sum_univ_one]
    simp [star_smul]
  refine ⟨fun _ => u,?_⟩
  simp only [he,hr,TensorProduct.norm_tmul,norm_smul,inner_smul_right,inner_self_eq_norm_sq_to_K]
  simp [hΩ,sq_abs]

private theorem squareLower_of_le {u D : ℕ → ℝ} {r : ℝ} (ht : Tendsto u atTop (𝓝 r))
    (h : ∀ n, u n ^ 2 ≤ D n) : SquareLower D (r^2) := by
  intro η hη
  exact ⟨_,_,_,_,ht.pow 2,ht.pow 2,by linarith only [hη],fun n => by linarith only [h n]⟩

theorem outerTrials_of_product {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    {ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}
    (hΩ : ‖Ω‖ = 1) (hρ : ∀ n, (ρ n).PosSemidef) (hr : ∀ n, (ρ n).trace = 1)
    (hp : ∀ n, product (ρ n) = ρ n) : OuterTrials ρ Ω A B := by
  intro X hX φ hφ
  obtain ⟨C,hC⟩ := hX
  let f n := (ρ n * X n).trace
  have hf (n : ℕ) : (f ∘ φ) n ∈ Icc (-C) C :=
    abs_le.mp ((abs_trace_state_mul_le (hρ _) (hr _) _).trans (hC _))
  obtain ⟨r,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hf
  refine ⟨ψ,hψ,r,r^2,r^2,⟨ht,squareLower_of_le ht ?_,squareLower_of_le ht ?_⟩,
    scalar_trialClosure hΩ r⟩
  · exact fun n => (trace_sq_le_pairs (hρ _) (hr _) _).1
  · intro n
    rw [hp]
    exact (trace_sq_le_pairs (hρ _) (hr _) _).2

end UniqueCFT.Entropy.Kosaki
end
