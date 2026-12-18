module

public import StressTensor.Affine.Replica.Envelope
public import StressTensor.Affine.Replica.Telescope
public import StressTensor.Affine.Replica.Distribution
public import StressTensor.Affine.Amplified.Scale

/-! A finite real-scale estimate for the high-mode overlap. Both the
Laplace parameter and the error in the last block are explicit. The
expectation uses the original critical state, with the outer shell
record already removed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Replica

open MeasureTheory QFTModel.Ising3D UniqueCFT.Observation UniqueCFT.Overlap
open UniqueCFT.Transfer (atom)
open UniqueCFT.Entropy (Pattern)
open Signal

variable {ν : CriticalState} {D : Finset Site} {κ : Type} [DecidableEq κ]
    {π : ↥D → κ} {r n m : ℕ} {bad : Finset ↥D} {b : Site → ℝ}
    {M s d ρ γ A t : ℝ}

def early (M A γ x : ℝ) : ℝ :=
  cost (Fintype.card GridColor.Color) 8 (M^3 * A) γ * x ^ (3/2 - 2*γ)

def late (M A γ x η ρ : ℝ) : ℝ := M^3 * A * x ^ (-(2*γ)) * (η^2 + 4*ρ)

theorem finite_cost (c : Control ν) (hπ : Fits π r) (hr : 0 < r) (hL : c.B*r ≤ 2^n)
    (hn : n ≤ m) (hpow : (2 : ℝ)^m ≤ s) (hM : 1 ≤ M)
    (hV : (D.card : ℝ) ≤ M^3 * s^3) (hd : 0 < d)
    (hb : ∀ i ∈ D, (b i)^2 ≤ d / varianceScale ν s)
    (hρ : 0 ≤ ρ) (hbad : (bad.card : ℝ) ≤ ρ * M^3 * s^3)
    (hgood : ∀ i j, π i = π j → i ∉ bad → b i.val = b j.val)
    (hγ : γ < 3/4) (hA : 0 < A)
    (hsize : ∀ k ≤ n, M^3 * s^3 * (d / varianceScale ν s) * Gibbs.gridEnvelope ν c.C k ^ 2 ≤
      M^3 * A * dyadicWidth (m+1) k ^ (-(2*γ))) (ht : 0 ≤ t) :
    moment ν π b t ≤ 2 * Real.exp
      (early M A γ (dyadicWidth (m+1) n) ^ 2 * t ^ 2 / 2 +
       t * late M A γ (dyadicWidth (m+1) n) (((r : ℝ) / (2 : ℝ)^n)^c.ζ) ρ) := by
  have hp : ∀ ω, 0 ≤ atom ν (ambient π n) ω := fun _ => measureReal_nonneg
  have h1 : ∑ ω, atom ν (ambient π n) ω = 1 :=
    UniqueCFT.Entropy.Transfer.sum_pattern ν.val _
  have hstep (k : ℕ) (hk : k ≤ n) := c.step hπ hr hL hk
    (Gibbs.grid_block_size (one_le_pow₀ hM (n := 3)) hpow (hk.trans hn))
  have hsd := div_nonneg hd.le (varianceScale_pos ν (lt_of_lt_of_le (by positivity) hpow)).le
  have hx := overlap_telescope π (C := GridColor.Color)
    (B := fun k => ↥(GridColor.blocks (fun i : ↥D => i.val) (4 * 2^k)))
    (A := fun _ => Pattern (ambient π n))
    (table π ν n) hn (Gibbs.gridEnvelope ν c.C) hp h1 rfl hstep hb hV
    (by norm_num) hsd (by positivity : 0 ≤ M^3 * A) hγ hsize
  rw [moment_eq ν π n]
  apply laplace_abs (pairWeight_nonneg hp) hx _ ht
  intro z
  have hbefore (i : ↥D) (ω : Pattern (ambient π n)) :
      |table π ν n (n+1) i ω| ≤ Gibbs.gridEnvelope ν c.C n :=
    c.layer_after hπ hr hL le_rfl i _
  have hcount : (bad.card : ℝ) ≤ ρ * (M^3 * s^3) := by rwa [← mul_assoc]
  refine (terminal_overlap hsd hb hgood hbefore (c.terminal_regular hπ hr hL)
    hV hcount z).trans ?_
  exact mul_le_mul_of_nonneg_right (hsize n le_rfl) (by positivity)

end StressTensor.Affine.Replica
end
