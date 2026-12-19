module

public import StressTensor.IsingIII.OPE.Buffered.Observation.Basic
import UniqueCFT.Analysis.HarmonicProfile
import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Topology.Constructions

/-! Uniform separation of the inserted pair in a moving background.
Every background point stays farther from the center than the displacement
of either endpoint, independently of the angular variable. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Observation

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
open scoped Topology

variable {Λ : Type*} {n : ℕ}

/-- One product neighborhood separates the center and both endpoints
from the background for every unit direction. -/
theorem eventually_separated {p : Point 2} {x : Config 2 n}
    (h : Function.Injective (Fin.cons p x)) :
    ∀ᶠ q in 𝓝 (p,x) ×ˢ 𝓝[>] (0 : ℝ), Function.Injective (Fin.cons q.1.1 q.1.2) ∧
      ∀ e : Point 2, radius e = 1 → Function.Injective
        (Fin.cons (q.1.1 + (q.2/2) • e) (Fin.cons (q.1.1 - (q.2/2) • e) q.1.2)) := by
  let L := 𝓝 (p,x) ×ˢ 𝓝[>] (0 : ℝ)
  have hx : Tendsto Prod.fst L (𝓝 (p,x)) := tendsto_fst
  have hr : Tendsto Prod.snd L (𝓝[>] (0 : ℝ)) := tendsto_snd
  have hc := hx.fst_nhds.finCons (A := fun _ : Fin (n+1) => Point 2) hx.snd_nhds
  have hi : ∀ᶠ q in L, Function.Injective (Fin.cons q.1.1 q.1.2) :=
    hc.eventually ((UniqueCFT.isOpen_distinct_config (n+1)).eventually_mem h)
  have hd : ∀ᶠ q in L, ∀ j, q.2 < dist q.1.1 (q.1.2 j) := by
    refine eventually_all.mpr fun j => ?_
    have hne : p ≠ x j := fun he => (Fin.cons_injective_iff.mp h).1 ⟨j, he.symm⟩
    exact (hr.mono_right nhdsWithin_le_nhds).eventually_lt
      (hx.fst_nhds.dist (tendsto_pi_nhds.mp hx.snd_nhds j)) (dist_pos.mpr hne)
  filter_upwards [hi, hd, hr.eventually eventually_mem_nhdsWithin] with q hq hdist hpos
  change 0 < q.2 at hpos
  refine ⟨hq, fun e he => ?_⟩
  have hb : ‖(q.2/2) • e‖ < q.2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hpos)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (half_pos hpos).le
      ((UniqueCFT.norm_le_euclidean_radius e).trans_eq he)) (half_lt_self hpos)
  rw [Fin.cons_injective_iff, Fin.cons_injective_iff]
  refine ⟨?_, ?_, (Fin.cons_injective_iff.mp hq).2⟩
  · rintro ⟨j, hj⟩
    cases j using Fin.cases with
    | zero =>
      have hn : e ≠ 0 := by
        rintro rfl
        norm_num [radius] at he
      rw [Fin.cons_zero] at hj
      have hs := sub_eq_iff_eq_add.mp hj
      rw [add_assoc, ← add_smul, add_halves] at hs
      have hzero : q.1.1 + q.2 • e = q.1.1 + 0 := by rw [add_zero, ← hs]
      exact smul_ne_zero hpos.ne' hn (add_left_cancel hzero)
    | succ j =>
      rw [Fin.cons_succ] at hj
      have hj' := hdist j
      rw [hj, dist_comm, dist_eq_norm, add_sub_cancel_left] at hj'
      exact (not_lt_of_ge hb.le) hj'
  · rintro ⟨j, hj⟩
    have hj' := hdist j
    rw [hj, dist_eq_norm, sub_sub_cancel] at hj'
    exact (not_lt_of_ge hb.le) hj'

/-- Analyticity of a continuation supplies angular continuity on the
same family of neighborhoods used for the pair limit. -/
theorem eventually_continuous_pair {K : SeparatedKernel Λ} {W : JointDistribution 2 Λ}
    (hK : IsContinuation W K) (Δ : ℝ) (σ : Λ) (l : Fin n → Λ)
    {p : Point 2} {x : Config 2 n} (h : Function.Injective (Fin.cons p x)) :
    ∀ᶠ q in 𝓝 (p,x) ×ˢ 𝓝[>] (0 : ℝ),
      ContinuousOn (fun e => pair Δ K σ l q.1.2 q.1.1 e q.2) {e | radius e = 1} := by
  filter_upwards [eventually_separated h] with q hq
  let y : Point 2 → Config 2 (n+2) := fun e =>
    Fin.cons (q.1.1 + (q.2/2) • e) (Fin.cons (q.1.1 - (q.2/2) • e) q.1.2)
  have hy : Continuous y := by unfold y; fun_prop
  unfold pair
  intro e he
  have hk := (hK.analytic (n+2) (Fin.cons σ (Fin.cons σ l)) (y e) (hq.2 e he)).continuousAt
  exact (continuousAt_const.mul (hk.comp hy.continuousAt)).continuousWithinAt

#check @eventually_separated
#print axioms eventually_separated
#check @eventually_continuous_pair
#print axioms eventually_continuous_pair

end StressTensor.IsingIII.OPE.Buffered.Observation
end
