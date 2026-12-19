module

public import StressTensor.IsingIII.RadialSpin.Odd.Half.Moment
public import StressTensor.IsingIII.RadialSpin.Odd.Charge.Main
import UniqueCFT.Lattice.TwoPoint.Full
import Mathlib.Tactic.Linarith

/-! A spin-odd current transforming under coordinate half turns has
zero charge on the isotropic magnetic insertion. The constant charge
records an even scalar below energy two. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd

open UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {J : Field μ} {χ : RealTest} {u : Space μ} {G : Ambient μ}

/-- A half turn containing the free index negates the constant charge.
The scalar record is fixed by the same half turn, so it vanishes. -/
theorem half_charge_zero (hJ : Conserved hμ hcf.1 3 J)
    (ho : ∀ i j, spin hμ (J i j) = -J i j)
    (hr : ∀ a b : Fin 3, a < b → ∀ i j, turn hμ a b (Real.pi/2) (J i j) =
      ((if i = a ∨ i = b then -1 else 1 : ℝ) * (if j = a ∨ j = b then -1 else 1 : ℝ)) • J i j)
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hv : ∀ v, reflect hμ v u = u)
    (hχ : Cutoff χ) (hs : 0 < s) (hb : s ≤ 1/1024)
    (hG : G ∈ localSpace μ (outside 1)) (j : Fin 3) :
    moment hμ hcf.1 3 J s χ (insertAt hμ hcf.1 Δ u 0 s) G (fun _ => 1) j = 0 := by
  obtain ⟨x, hx, he, hm⟩ := constant_state hμ hcf hJ ho hu hn hχ hs hb j
  obtain ⟨_, hK, _⟩ := hcf.2
  obtain ⟨hl, hh⟩ := UniqueCFT.TwoPoint.strict_dimension_bounds (ν := ν) hμ hcf.1 hK
  have hscalar := even_scalar hμ hcf (by linarith only [hl]) (by linarith only [hh]) he hm
  have hf (v : Point 2) : reflectLp hμ v x.val = x.val := by
    rw [← reflect_val, hscalar v]
  obtain ⟨k, l, hkl, hj⟩ : ∃ k l : Fin 3, k < l ∧ (j = k ∨ j = l) := by
    obtain ⟨k, hk⟩ := exists_ne j
    rcases lt_or_gt_of_ne hk with h | h
    · exact ⟨k, j, h, Or.inr rfl⟩
    exact ⟨j, k, h, Or.inl rfl⟩
  have ht := moment_half hμ hcf.1 hJ.mode hkl (hr k l hkl) hv hχ s s x.val j
  have hz : ⟪x, x⟫ =
      moment hμ hcf.1 3 J s χ (insertAt hμ hcf.1 Δ u 0 s) x.val (fun _ => 1) j := hx.inner x
  rw [hf, hf, ite_eq_left hj, neg_one_mul, ← hz] at ht
  exact hx.zero ((inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith only [ht])) hG

theorem half_neutral (hJ : Conserved hμ hcf.1 3 J)
    (ho : ∀ i j, spin hμ (J i j) = -J i j)
    (hr : ∀ a b : Fin 3, a < b → ∀ i j, turn hμ a b (Real.pi/2) (J i j) =
      ((if i = a ∨ i = b then -1 else 1 : ℝ) * (if j = a ∨ j = b then -1 else 1 : ℝ)) • J i j)
    (hu : Mode hcf.1 Δ u) (hn : spin hμ u = -u) (hv : ∀ v, reflect hμ v u = u)
    (hχ : Cutoff χ) : Neutral hμ hcf.1 3 J u χ := by
  intro s hs hb G hG
  exact ⟨half_charge_zero hμ hcf hJ ho hr hu hn hv hχ hs hb hG,
    rotation_center_zero hμ hcf hJ ho hu hn hχ hs hb hG⟩

end StressTensor.IsingIII.RadialSpin.Odd
end
