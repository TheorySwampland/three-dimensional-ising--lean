module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Energy
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Charge.Rotation
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Skew.Main
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rotation charge is the skew part of a linear flux. Its trace
first vanishes by the spin bound one rank lower. The resulting tracefree
skew part has the larger Casimir eigenvalue, so the same bound annihilates
it. At rank two the even gap by itself suffices. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {n : ℕ} {u : Space μ} {χ : RealTest}

/-- Once the head trace vanishes the entire skew charge has spin n + 1. -/
theorem rotation_casimir {B : Index (n+2) → Space μ} {L : Ambient μ → Index (n+2) → ℝ}
    (hr : ∀ v, Records (B v) (fun G => skew (L G) v))
    (hl : ∀ G, lowerSymmetric (L G)) (ht : ∀ G, lowerTracefree (L G))
    (hz : ∀ G ∈ localSpace μ (outside 1), ∀ w, traceHead (L G) w = 0) :
    ∀ v, casimir B v = (((n+1 : ℕ):ℝ)*(((n+1:ℕ):ℝ)+1)) • B v := by
  apply casimir_of_reading
  intro x v
  rw [reading_eq (f := fun G => skew (L G)) hr, Nat.cast_succ,
    show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  exact casimir_skew (hl _) (tracefree_of_traceHead (hl _) (ht _)
    (hz _ (below_outside μ x.property))) v

theorem rotation_trace_zero {J B : Index (n+3) → Space μ}
    (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hm : ∀ v, Mode hcf.1 d (J v)) (hv : ∀ w, reflect hμ w u = u)
    (hχ : Cutoff χ)
    (hr : ∀ v, Records (B v) (fun G => skew (linearFlux hμ hcf.1 d J s χ u G) v))
    (he : ∀ v, UniqueCFT.Radial.Even hμ (B v)) (hb : ∀ v, Mode hcf.1 e (B v))
    (hd : e < ((n+1:ℕ):ℝ)+1) (G : Ambient μ) (hG : G ∈ localSpace μ (outside 1))
    (w : Index (n+1)) : traceHead (linearFlux hμ hcf.1 d J s χ u G) w = 0 := by
  obtain ⟨hD, h₁, h₂, h₃⟩ := trace_states hμ hcf hsym ht hc hm hv hχ hr
  have hz := even_tensor_zero hμ hcf (Nat.succ_pos n) hd h₁ h₂ h₃
    (contract_even hμ he) (contract_mode hcf.1 hb)
  exact (hD w).zero (congrFun hz w) hG

theorem rotation_vector_zero {J B : Index (n+2) → Space μ}
    (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hm : ∀ v, Mode hcf.1 d (J v)) (hv : ∀ w, reflect hμ w u = u)
    (hχ : Cutoff χ)
    (hr : ∀ v, Records (B v) (fun G => skew (linearFlux hμ hcf.1 d J s χ u G) v))
    (hcB : Covariant hμ B) (he : ∀ v, UniqueCFT.Radial.Even hμ (B v))
    (hb : ∀ v, Mode hcf.1 (Δ+n) (B v)) : B = 0 := by
  cases n with
  | zero =>
    obtain ⟨_, hK, _⟩ := hcf.2
    obtain ⟨hl, hh⟩ := UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK
    simp only [Nat.cast_zero, add_zero] at hb
    exact funext fun v => (hb v).even_zero hμ
      (by linarith only [hl]) (by linarith only [hh]) (he v)
  | succ k =>
    have hd : Δ + ((k+1:ℕ):ℝ) < ((k+1:ℕ):ℝ)+1 := by
      linarith only [magnetic_lt_one hμ hcf]
    have hz := rotation_trace_zero hμ hcf hsym ht hc hm hv hχ hr he hb hd
    have hC := rotation_casimir (L := linearFlux hμ hcf.1 d J s χ u) hr
      (linearFlux_symmetric hμ hcf.1 hsym hm s hχ u)
      (linearFlux_tracefree hμ hcf.1 ht hm s hχ u) hz
    have hd' : Δ + ((k+1:ℕ):ℝ) < ((k+1+1:ℕ):ℝ)+1 := by
      rw [Nat.cast_succ (k+1)]
      linarith only [hd]
    exact funext (rank_zero hμ hcf hcB (Nat.succ_pos _) hd' he hb hC)

theorem rotation_odd_zero {J : Index (n+2) → Space μ}
    (hsym : Symmetric J) (ht : Tracefree J) (hc : Covariant hμ J)
    (hp : ∀ v, UniqueCFT.Radial.Primary hμ hcf.1 ((n:ℝ)+3) (J v))
    (ho : ∀ v, spin hμ (J v) = -J v) (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u)
    (hv : ∀ w, reflect hμ w u = u) (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024)
    {G : Ambient μ} (hG : G ∈ localSpace μ (outside 1)) (v : Index (n+2)) :
    skew (linearFlux hμ hcf.1 ((n:ℝ)+3) J s χ u G) v = 0 := by
  obtain ⟨B, hr, hB, hm, _, he⟩ := rotation_states hμ hcf hsym ht hc hp hu hn hv
  have hz := rotation_vector_zero hμ hcf hsym ht hc (fun w => (hp w).mode)
    hv hχ (hr hχ hs hb) hB (he ho) hm
  exact (hr hχ hs hb v).zero (congrFun hz v) hG

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
