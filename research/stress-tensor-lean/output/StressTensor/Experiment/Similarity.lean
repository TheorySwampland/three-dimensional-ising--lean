module

public import StressTensor.Experiment.Transport
import Mathlib.Tactic.FinCases

/-! The similarity law of the radial experiment follows by reindexing
the microscopic sums. Both magnetic slots keep their physical unit,
and the only remaining scalar is the reciprocal volume of the bump. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Lower.Radial (transport Remote PairSimilarity)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor}
    {μ : FieldLaw} {R : WightmanFamily 2} {Δ β κ : ℝ}
    {f : Fin 2 → RealTest} {g k : RealTest} {H : Point 2 → Tensor}
    {L r : ℝ} {x : Point 2} {A : Tensor}

theorem Converges.smul (h : Converges ν z H f L) (hf : IsCompactFamily f) (c : ℝ) :
    Converges ν z (c • H) f (c * L) := by
  intro b ω hb hω hu
  refine ((h b ω hb hω hu).const_mul c).congr' (eventually_curry_iff.mpr ?_)
  refine Eventually.of_forall fun t => ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (raw_smul ν z hf (Contact.coarseSide t a⁻¹) (b * Contact.coarseCutoff ω t) ha H c).symm

theorem Converges.reading_eq (h : Converges ν z (Ward.project H) f L) :
    reading ν z 2 H f = L := by
  have hn := scales_neBot
  exact (h 1 (1/2) one_pos (by norm_num) (by norm_num)).limUnder_eq

theorem exterior_pair (he : Lower.Exterior 1 g k) :
    IsCompactFamily ![g,k] ∧ Separated (fun y => Bump.φ 1 y • A) ![g,k] := by
  refine ⟨?_,fun y hy i z hz e => ?_⟩
  · intro i
    fin_cases i
    · exact he.compact_f
    exact he.compact_g
  have hy' : radius y < 1 := Bump.tensor_inside one_pos A hy
  subst z
  fin_cases i
  · exact (he.outside_f hz).not_ge hy'.le
  exact (he.outside_g hz).not_ge hy'.le

theorem centered_move (hr : 0 < r) (x : Point 2) (A : Tensor) :
    (fun y => moveTest x r (Bump.centered r x) y • A) =
      (r^3)⁻¹ • (fun y => Bump.φ 1 y • A) := by
  funext y
  rw [moveTest_apply _ hr, Bump.centered_apply, add_sub_cancel_right,
    Bump.tensor_scale_one hr, inv_smul_smul₀ hr.ne']
  rfl

theorem Centered.similarity (hc : Centered ν z β κ)
    (hw : IsMagneticCFTLimit ν z μ R Δ) :
    PairSimilarity Δ (reading ν z) := by
  intro t ht p u v hp U hU
  have hf : IsCompactFamily ![u,v] := by
    intro i
    fin_cases i
    · exact hp.compact_f
    exact hp.compact_g
  obtain ⟨he,hs⟩ := exterior_pair (A := U) (hp.unit Δ ht)
  have hu := hc.separated hw _ _ (Bump.tensor_test_zero one_pos hU) he hs
  have hh := hu.smul he ((t^3)⁻¹)
  rw [project_weight, ← centered_move ht p] at hh
  have hg : ![transport Δ p t u, transport Δ p t v] =
      fun i => transport Δ p t (![u,v] i) := by
    funext i
    fin_cases i <;> rfl
  rw [hg] at hh
  have hv := hh.of_moved hw (hc.mass _) (Bump.centered_compact ht p) hf ht
  have eq : Bump.tensor t p U = fun y => Bump.centered t p y • U :=
    funext (Bump.tensor_apply t p U)
  rw [eq,hg]
  apply Converges.reading_eq
  rw [project_weight]
  exact hv

end StressTensor.Experiment
end
