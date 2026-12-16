module

public import UniqueCFT.Lattice.PlaneRecordTrial
public import UniqueCFT.Lattice.Strip.Window.Restriction

/-!
# Comparing finite restrictions of the critical spin field

At each scale a sufficiently large finite volume gives a small
operator-norm error after multiplying by the trace functional norm.
Pinching the measured coordinates can only decrease this error.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Mutual Entropy.Kosaki Filter StripWindow PulseWord.Algebra
open QFTModel.Ising3D (CriticalState)
open scoped Topology Matrix.Norms.L2Operator

namespace StripWindow

variable {I J S T L R : ℕ → Type*}
    [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
    [∀ n, DecidableEq (I n)] [∀ n, DecidableEq (J n)]
    [∀ n, DecidableEq (L n)] [∀ n, DecidableEq (R n)]
    {ρ σ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ}

theorem Aligned.readPair [∀ n, Fintype (L n)] [∀ n, Fintype (R n)]
    (h : Aligned ρ σ) (e : ∀ n, I n ≃ S n × L n) (f : ∀ n, J n ≃ T n × R n) :
    Aligned (fun n => readPair (e n) (f n) (ρ n)) (fun n => readPair (e n) (f n) (σ n)) := by
  unfold Aligned
  refine squeeze_zero (fun _ => deviation_nonneg _ _) ?_ h
  intro n
  rw [deviation, deviation, product_readPair, product_readPair]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg (traceFunctional (I n × J n)))
  simp only [Mutual.readPair, ← readOn_sub]
  exact add_le_add (norm_readOn_le _ _) (norm_readOn_le _ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B : VonNeumannAlgebra H}

/-- Recovery with bounded real and imaginary parts, both preserving the
two finite spin records. -/
def BoundedRecordTrials (e : ∀ n, I n ≃ S n × L n) (f : ∀ n, J n ≃ T n × R n)
    (ρ : ∀ n, Matrix (I n × J n) (I n × J n) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ u : Trial A B, ∃ Y Z : ∀ n, Matrix (I n × J n) (I n × J n) ℝ,
    BoundedTest Y ∧ BoundedTest Z ∧
    (∀ n, readPair (e n) (f n) (Y n) = Y n) ∧
    (∀ n, readPair (e n) (f n) (Z n) = Z n) ∧
    Tendsto (fun n => (ρ n * Y n).trace) atTop (𝓝 (inner ℂ Ω (u.joint Ω)).re) ∧
    Tendsto (fun n => domainSquare (ρ n) (Y n) (Z n)) atTop (𝓝 (‖u.joint Ω‖ ^ 2)) ∧
    Tendsto (fun n => rangeSquare (product (ρ n)) (Y n) (Z n)) atTop (𝓝 (‖u.reference Ω‖ ^ 2))

theorem BoundedRecordTrials.measured {e : ∀ n, I n ≃ S n × L n} {f : ∀ n, J n ≃ T n × R n}
    (h : BoundedRecordTrials e f ρ Ω A B) :
    RecoversBounded (fun n => readPair (e n) (f n) (ρ n)) Ω A B := by
  intro u
  obtain ⟨Y,Z,hY₀,hZ₀,hY,hZ,hl,hd,hs⟩ := h u
  refine ⟨Y, Z, hY₀, hZ₀, hl.congr (fun n => ?_), hd.congr (fun n => ?_),
    hs.congr (fun n => ?_)⟩
  · have he := trace_readOn_mul (regroup (e n) (f n)) (ρ n) (Y n)
    change _ = (ρ n * readPair _ _ (Y n)).trace at he
    rw [hY] at he
    exact he.symm
  · exact (domainSquare_readOn (regroup (e n) (f n)) (ρ n) (hY n) (hZ n)).symm
  · rw [product_readPair]
    exact (rangeSquare_readOn (regroup (e n) (f n)) _ (hY n) (hZ n)).symm

/-- For varying alphabets, the accuracy requirement can depend on the
sites at each scale. The selected volumes need not be nested. -/
theorem align_plane_restrictions (ν : CriticalState) (P : ℕ → Pair) :
    ∃ b : ℕ → Finset PlaneSite, ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∀ U : ℕ → Finset PlaneSite, (∀ n, b (ψ n) ⊆ U n) →
        Aligned (fun n => (P (ψ n)).restricted ν (U n))
          (fun n => localJoint (planeLaw ν) (P (ψ n)).disjoint) := by
  have h (n : ℕ) : ∀ᶠ U in atTop,
      deviation ((P n).restricted ν U) (localJoint (planeLaw ν) (P n).disjoint) <
        1 / ((n : ℝ) + 1) :=
    (tendsto_deviation ((P n).tendsto_restricted ν) tendsto_const_nhds).eventually_lt_const
      (by positivity)
  choose b hb using fun n => eventually_atTop.mp (h n)
  refine ⟨b, fun ψ hψ U hU => ?_⟩
  unfold Aligned
  exact squeeze_zero (fun _ => deviation_nonneg _ _)
    (fun n => (hb _ _ (hU n)).le)
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hψ.tendsto_atTop)

end StripWindow
end UniqueCFT
end
