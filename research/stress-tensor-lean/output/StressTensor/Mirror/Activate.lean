module

public import StressTensor.Mirror.Seed
public import StressTensor.Route.Pair.Shift
import NonzeroQFT.AtlasUpperCubeGeometry
import UniqueCFT.Lattice.TwoPoint.Pointwise

/-! Freeze an arbitrarily long lattice pair after a single comparison
of its ordered predictions. No assumption on its growth is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror.Frame

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology RealInnerProductSpace

variable {B κ δ : ℝ}
    {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {Δ c : ℝ} {z : ℝ → NormalizationFactor}
    {hμ : IsSubsequentialScalingLimit ν p b μ} {hs : IsScaleCovariant μ Δ}
    {k : Frame} {P : Native.Response hμ hs} {V : Point 2 → ℝ → Lp ℝ 2 μ.toMeasure}

theorem activate (r : Realization ν p a μ) (hf : IsFullScalingLimit ν p μ)
    (hv : Joint.MagneticFamily ν p μ z V) (hn : P.W Native.face ≠ 0)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P))
    (hpar : Admissible B κ δ) (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0)
    (m : ℕ) :
    ∃ h : ℕ, m ≤ h ∧ Growth (magnitude ν (k.supported h)) B (threshold B κ) := by
  obtain ⟨t, ht, hu, hg⟩ := k.pair_step P V hn hl hpar hfu hc
  let H (j : ℕ) := ⌊t/a j⌋₊
  have hh : Tendsto (fun j => a j * (H j : ℝ)) atTop (𝓝 t) :=
    UniqueCFT.tendsto_floor_distance r.limit.1 ht (v := fun _ => t) tendsto_const_nhds
  have h₁ := k.pair_norm r hs (D := P.data V) hv hh ht hu
  have h₂ := k.pair_norm r hs (D := P.data V) hv hh ht (hu.trans hpar.one_lt.le)
  have he := (h₁.const_mul (threshold B κ)).eventually_lt h₂ hg
  have hseed := (reciprocal r.limit.1).eventually (uniform_seed hf hs hl hpar)
  obtain ⟨j, hj, hseed', hm, hr⟩ := (he.and (hseed.and
    ((Route.Pair.eventually_inside r.limit.1 ht m).and
      (Route.Pair.eventually_inside r.limit.1 one_pos 1)))).exists
  have hsmall : t ≤ 1 := by
    have ht' := le_mul_of_one_le_left ht.le k.stretch_ge_one
    linarith
  have hinner : Inside (1/a j) (box (max 1 (H j))) := by
    intro i hi
    exact (mem_box_iff_latticeRadius_le.mp hi).trans
      (max_le hr (Nat.floor_mono (div_le_div_of_nonneg_right hsmall (r.limit.1.1 j).le)))
  refine ⟨H j, hm, hseed' _ _ (k.supported (H j)) (k.character (H j)) hinner ?_⟩
  rw [mul_left_comm] at hj
  rw [← mul_div_assoc, mul_one]
  exact lt_of_mul_lt_mul_left hj (sq_nonneg _)

theorem growing (hf : IsFullScalingLimit ν p μ)
    (hv : Joint.MagneticFamily ν p μ z V) (hn : P.W Native.face ≠ 0)
    (hl : ProfileLine (LocalCharacter hμ k) δ (k.vector P))
    (hpar : Admissible B κ δ) (hfu : Joint.ShellFusion (P.data V) Δ c) (hc : c ≠ 0) :
    ∃ h : ℕ, 0 < h ∧ Growth (magnitude ν (k.supported h)) B (threshold B κ) := by
  obtain ⟨s, _, ⟨r⟩⟩ := exists_realization (ν := ν) hμ
  exact activate r hf hv hn hl hpar hfu hc 1

end StressTensor.Mirror.Frame
end
