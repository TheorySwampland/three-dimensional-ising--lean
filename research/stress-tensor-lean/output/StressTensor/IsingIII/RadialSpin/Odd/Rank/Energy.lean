module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Span.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Square.Main
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! The full tensor form of the even energy bound. The rank is positive
and the tensor need not be primary. The constant charge of an odd
current would violate this bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {Q : Index n → Space μ}

theorem even_tensor_zero (hn : 1 ≤ n) (hd : d < (n:ℝ)+1)
    (hs : Symmetric Q) (ht : Tracefree Q) (hc : Covariant hμ Q)
    (he : ∀ v, UniqueCFT.Radial.Even hμ (Q v)) (hm : ∀ v, Mode hcf.1 d (Q v)) :
    Q = 0 :=
  funext (rank_zero hμ hcf hc hn hd he hm (casimir_symmetric hs ht))

theorem even_tensor_energy (hn : 1 ≤ n)
    (hs : Symmetric Q) (ht : Tracefree Q) (hc : Covariant hμ Q)
    (he : ∀ v, UniqueCFT.Radial.Even hμ (Q v)) (hm : ∀ v, Mode hcf.1 d (Q v))
    (hne : Q ≠ 0) : (n:ℝ)+1 ≤ d :=
  le_of_not_gt fun hd => hne (even_tensor_zero hμ hcf hn hd hs ht hc he hm)

include hμ hcf in
theorem magnetic_lt_one : Δ < 1 := by
  obtain ⟨_, hK, _⟩ := hcf.2
  linarith only [(UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK).2]

variable {J : Index (n+2) → Space μ} {u : Space μ} {χ : RealTest} {s : ℝ} {G : Ambient μ}

theorem constant_odd_zero (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n:ℝ)+3) (J v))
    (ho : ∀ v, spin hμ (J v) = -J v) (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u)
    (hv : ∀ w, reflect hμ w u = u) (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (v : Index (n+1)) :
    constantFlux hμ hcf.1 ((n:ℝ)+3) J s χ u G v = 0 := by
  obtain ⟨P, hr, hP, htr, hcov, hm, _, he⟩ := constant_states hμ hcf hsym ht hc hp hu hn hv
  have hd : Δ + ((n:ℝ)+1) < ((n+1:ℕ):ℝ)+1 := by
    rw [Nat.cast_succ]
    linarith only [magnetic_lt_one hμ hcf]
  have hz := even_tensor_zero hμ hcf (Nat.succ_pos n) hd hP htr hcov (he ho) hm
  exact (hr hχ hs hb v).zero (congrFun hz v) hG

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
