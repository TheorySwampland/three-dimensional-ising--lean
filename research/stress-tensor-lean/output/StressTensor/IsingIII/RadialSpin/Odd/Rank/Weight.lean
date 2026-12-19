module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
public import StressTensor.IsingIII.RadialSpin.Odd.Field

/-! Fixing the remaining tensor indices produces a two-index current.
The free indices of the constant flux and the extra coordinate of
the linear flux are kept explicit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {n : ℕ} {E : Type*}

def slice (J : Index (n+2) → E) (w : Index n) (i j : Fin 3) : E :=
  J (Fin.cons i (Fin.cons j w))

def skew [Sub E] (L : Index (n+2) → E) (v : Index (n+2)) : E :=
  L v - L (v ∘ Equiv.swap 0 1)

def traceHead [AddCommMonoid E] (L : Index (n+2) → E) (v : Index n) : E :=
  ∑ i : Fin 3, L (Fin.cons i (Fin.cons i v))

def lowerSymmetric (L : Index (n+1) → E) : Prop :=
  ∀ b : Fin 3, Symmetric (fun v : Index n => L (Fin.cons b v))

def lowerTracefree [AddCommMonoid E] (L : Index (n+1) → E) : Prop :=
  ∀ b : Fin 3, Tracefree (fun v : Index n => L (Fin.cons b v))

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    (d : ℝ) (J : Index (n+2) → Space μ) (s : ℝ) (χ : RealTest) (u : Space μ) (G : Ambient μ)

def constantFlux (v : Index (n+1)) : ℝ :=
  moment hμ hs d (slice J (Fin.tail v)) s χ (insertAt hμ hs Δ u 0 s) G (fun _ => 1) (v 0)

def linearFlux (v : Index (n+2)) : ℝ :=
  moment hμ hs d (slice J (Fin.tail (Fin.tail v))) s χ
    (insertAt hμ hs Δ u 0 s) G (fun x => x (v 0)) (v 1)

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
