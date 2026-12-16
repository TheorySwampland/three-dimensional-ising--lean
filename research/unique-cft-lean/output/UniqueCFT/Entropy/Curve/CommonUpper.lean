module

public import UniqueCFT.Entropy.Curve.CommonLimit
public import UniqueCFT.Entropy.Curve.RecordLimit
public import UniqueCFT.Entropy.Curve.CopyChain

/-! Four separated mutual information limits determine the entire
charge tested on the quantum left window. The record on the left may
share a boundary with that window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Filter TopologicalSpace
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A E P Q : VonNeumannAlgebra H} {f g h k r : ℕ → ℝ}

structure CommonUpper (S : Finset Site → Finset Site → ℝ) (N : ℕ → ℝ)
    (Ω : H) (M D : Set ℂ → VonNeumannAlgebra H) (P A Y : Set ℂ) : Prop where
  quantum : UpperReading (fun n => pinReading S (N n) P ∅ A Y)
    (chargeAt Ω (D P) (join (D P) (M Y)) (M A))
  classical : UpperReading (fun n => readReading S (N n) P A Y)
    (chargeAt Ω (D P) (join (D P) (D Y)) (M A))

theorem record_four_upper [SeparableSpace H] (v : Vacuum Ω) (hc : MatrixChains H)
    (he : Apart E E) (ha : Approximable A) (hae : Apart A E) (hpq : P ≤ Q)
    (hd : Apart (join A E) Q) (hf : FiniteInfo Ω (join A E) Q)
    (h₁ : Tendsto f atTop (𝓝 (mutualInfo Ω (join A E) Q)))
    (h₂ : Tendsto g atTop (𝓝 (mutualInfo Ω (join A E) P)))
    (h₃ : Tendsto h atTop (𝓝 (mutualInfo Ω E Q)))
    (h₄ : Tendsto k atTop (𝓝 (mutualInfo Ω E P)))
    (hr : ∀ n, r n = f n - g n - h n + k n) :
    UpperReading r (chargeAt Ω (join E P) (join E Q) A) := by
  have ht := (((h₁.sub h₂).sub h₃).add h₄).congr (fun n => (hr n).symm)
  refine ⟨_,?_,fun _ hy => ht.eventually_lt_const hy⟩
  rw [join_comm A E] at hd hf ⊢
  rw [join_comm E P,join_comm E Q]
  exact (record_charge_limit v he ha hae hpq hd hf (fun hf he ha hd =>
    record_chain hc v.unit hf he ha hd)).le

end UniqueCFT.Entropy.Sweep.Curve
end
