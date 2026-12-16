module

public import UniqueCFT.Lattice.Report.Vector.Value
import Mathlib.Tactic.Positivity

/-! Every analytic gain gives a well-defined block map on the closure
of its physical samples. The finite analytic trials identify each
fiber of the closed graph without an additional continuity hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Set Filter
open scoped Classical ENNReal Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n d : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {u v : Space P.menu.A}

theorem trial_tendsto (h : (u,v) ∈ closure (Samples P n w a D.slot D.parameter)) :
    Tendsto (fun j => D.vectorTrial j u) atTop (𝓝 v) := by
  obtain ⟨C,_,hC⟩ := D.value_control
  have hρ := radial_rate_pos w
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hρ.le 8)
    (pow_lt_one₀ hρ.le w.hi (by decide : (8:ℕ) ≠ 0))
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_)
    (show Tendsto (fun j => C*((w.value*(3/4))^8)^j) atTop (𝓝 0) from
      (mul_zero C) ▸ ht.const_mul C)
  rw [dist_eq_norm]
  exact hC j u v h

set_option synthInstance.maxHeartbeats 100000 in
theorem block_map : Nonempty (BlockMap P n w a D.slot D.parameter) := by
  have hG : Samples P n w a D.slot D.parameter ⊆ P.states w a ×ˢ P.states w a := by
    rintro _ ⟨_,W,Y,_,_,_,rfl⟩
    exact ⟨W.mem_states w a,Y.mem_states w a⟩
  have hK := P.states_compact w a
  have hs := closure_minimal hG (hK.prod hK).isClosed
  have hg := (hK.prod hK).of_isClosed_subset isClosed_closure hs
  obtain ⟨T,ht,ht'⟩ := CompactGraph.exists_map hg (fun _ _ _ hy hz =>
    tendsto_nhds_unique (D.trial_tendsto hy) (D.trial_tendsto hz))
  refine ⟨⟨_,T,hg.image continuous_fst,?_,?_,ht,ht'⟩⟩
  · rintro _ ⟨_,hp,rfl⟩
    exact (hs hp).1
  · intro x hx
    exact (hs ((ht' x _).mpr ⟨hx,rfl⟩)).2

theorem actual (B : BlockMap P n w a D.slot D.parameter)
    {W : Allowed P s} {Y : Allowed P (s*n)} (h : D.Realized W Y) :
    W.radial w a ∈ B.domain ∧ B.step (W.radial w a) = Y.radial w a :=
  B.actual h.1 h.2

theorem parameter_calibrated (C : P.Certified d n) (w : Weight)
    (a b : P.menu.A) (i : P.menu.I) :
    (calibrated C w a b i).parameter = (fun _ W => W.automatic d n b) := by
  funext _ W
  exact W.gain_radial w a b d n

def calibrated_map (C : P.Certified d n) (w : Weight) (a b : P.menu.A) (i : P.menu.I)
    (B : BlockMap P n w a i (fun _ W => W.automatic d n b)) :
    BlockMap P n w a (calibrated C w a b i).slot (calibrated C w a b i).parameter where
  domain := B.domain
  step := B.step
  compact := B.compact
  source := B.source
  target := B.target
  uniform := B.uniform
  graph := by
    rw [parameter_calibrated]
    exact B.graph

end UniqueCFT.Report.Radial.Step
end
