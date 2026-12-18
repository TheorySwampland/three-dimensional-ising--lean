module

public import StressTensor.Sampling
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.Normalization

/-! A sufficient moving-site criterion, used to pass from conditional
predictions on disjoint boxes to the two different site quantifiers. -/

@[expose] public section
noncomputable section
namespace StressTensor

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

/-- Convergence at any tuple of representatives of the distinct centers.
This is a proof criterion, stronger than the nearest-site clause. -/
def MovingLimit (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (K : MixedKernel) : Prop :=
  ∀ (k m : ℕ) (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    ∀ (A : Fin k → Tensor) (p : ℝ → Fin k → Site) (q : ℝ → Fin m → Site),
      (∀ i, Tendsto (fun a => latticePoint a (p a i)) (𝓝[>] 0) (𝓝 (x i))) →
      (∀ j, Tendsto (fun a => latticePoint a (q a j)) (𝓝[>] 0) (𝓝 (y j))) →
      Tendsto (fun a => latticeMoment ν z ℓ a (p a) (q a) A) (𝓝[>] 0) (𝓝 (K k m x y A))

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {C : ℝ}

theorem MovingLimit.separated (h : MovingLimit ν z ℓ K) : HasSeparatedLimit ν z ℓ K := by
  intro k m x y hs A p q hn
  exact h k m x y hs A p q (sample_tendsto (fun a ha => (hn a ha).1))
    (sample_tendsto (fun a ha => (hn a ha).2))

theorem separated_pair {y : Point 2} (hy : y ≠ 0) :
    IsSeparated ![0, y] (Fin.elim0 : Config 2 0) := by
  rw [separated_iff]
  refine ⟨?_, Function.injective_of_subsingleton _, fun _ j => Fin.elim0 j⟩
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all

theorem MovingLimit.stress_pair (h : MovingLimit ν z ℓ K)
    (formula : ∀ (y : Point 2), y ≠ 0 → ∀ A B : Tensor,
      A.IsSymm → A.trace = 0 → B.IsSymm → B.trace = 0 →
      K 2 0 ![0, y] Fin.elim0 ![A, B] =
        C / radius y ^ 6 * contract A (transform (inversionMatrix y) B)) :
    HasStressTwoPoint ν z ℓ C K := by
  intro y hy A B ha hb hc hd
  refine ⟨formula y hy A B ha hb hc hd, fun p hp => ?_⟩
  refine h 2 0 ![0, y] Fin.elim0 (separated_pair hy) ![A, B] (fun a => ![0, p a])
    (fun _ => Fin.elim0) ?_ (fun j => Fin.elim0 j)
  intro i
  fin_cases i
  · have h0 (a : ℝ) : latticePoint a 0 = 0 := by ext d; simp [latticePoint]
    simpa only [Fin.zero_eta, Matrix.cons_val_zero, h0] using
      (tendsto_const_nhds (x := (0 : Point 2)) (f := 𝓝[>] (0 : ℝ)))
  · exact hp

end StressTensor
end
