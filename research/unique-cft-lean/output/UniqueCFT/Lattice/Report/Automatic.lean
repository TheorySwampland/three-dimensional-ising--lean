module

public import UniqueCFT.Lattice.Report.Orbit
public import UniqueCFT.Lattice.Report.GainFormula
public import UniqueCFT.Lattice.Report.Response.Block.Compact
import Mathlib.Tactic.Linarith

/-! A finite calibration rule for arbitrarily long exact orbits. The
gain is computed solely from one-site conditional coordinates, with a
constant external table. The target slot is still chosen according to
the applicable fine-mesh neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Filter QFTModel.Ising3D
open Instrument (KernelLimit)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n d : ℕ} {r δ : ℝ}

namespace Allowed

variable (W : Allowed P s)

/-- A uniquely determined everywhere version of the one-cell kernels. -/
def conditional : Site → (Site → P.menu.A) → Law P.menu.A :=
  (Instrument.exists_kernelLimit W.specification).choose

theorem limit : KernelLimit W.copies ν.val W.conditional :=
  (Instrument.exists_kernelLimit W.specification).choose_spec

theorem conditional_unique {Q : Site → (Site → P.menu.A) → Law P.menu.A}
    (hQ : KernelLimit W.copies ν.val Q) : Q = W.conditional := by
  funext i x
  ext b
  exact tendsto_nhds_unique (hQ _ (ExteriorBox.cube i) x b) (W.limit _ (ExteriorBox.cube i) x b)

theorem conditional_lower (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    P.menu.floor / 2 ≤ (W.conditional i x).mass b := by
  apply ge_of_tendsto (W.limit i (ExteriorBox.cube i) x b)
  exact .of_forall fun _ => Instrument.conditioned_lower _ _ _ _ _ fun _ => W.lower _ _

/-- Evaluate the analytic gain on the finitely many one-site entries
needed inside the calibration box. -/
def data (d n : ℕ) (a : P.menu.A) : GainData d n P.menu.A :=
  Instrument.entry W.conditional (buffer d n) (fun _ => a)

def automatic (d n : ℕ) (a : P.menu.A) : ℝ :=
  GainData.gain p P.menu.mark (fun _ => a) (W.data d n a)

end Allowed

namespace Orbit

/-- A single finite gain formula with a common reference letter is
used at every step along the orbit. -/
def Automatic (O : Orbit P s n) (d : ℕ) (a : P.menu.A) : Prop :=
  ∀ k, O.gain k = (O.state k).automatic d n a

end Orbit

namespace Protocol

/-- The buffer, ratio, tolerance and gain bounds are chosen once. -/
structure Certified (P : Protocol ν p) (d n : ℕ) where
  tolerance : ℝ
  ready : P.Ready n tolerance
  low : ℝ
  high : ℝ
  pos : 0 < low
  upper : 0 < high
  second : ∀ s, ∀ W : Allowed P s, ∀ a, 0 < GainData.second p P.menu.mark (fun _ => a) (W.data d n a)
  close : ∀ s, ∀ W : Allowed P s, ∀ a,
    |W.automatic d n a / W.referenceGain n - 1| ≤ tolerance
  range : ∀ s, ∀ W : Allowed P s, ∀ a, W.automatic d n a ∈ Set.Icc low (high * n)

theorem eventually_certified (P : Protocol ν p) (hr : r < 1/2)
    (hf : tsupport ⇑p.test ⊆ Metric.closedBall 0 r) :
    ∃ d : ℕ, 2 ≤ d ∧ ∀ᶠ n : ℕ in atTop, Nonempty (P.Certified d n) := by
  obtain ⟨δ, hd, hready⟩ := P.eventually_ready
  obtain ⟨d, hD, hbox⟩ := P.box_calibration hr hf (show 0 < min δ (1/2) by positivity)
  obtain ⟨c, C, hc, hC, hb⟩ := P.reference_bounds
  refine ⟨d, hD, ?_⟩
  filter_upwards [hready, hbox, hb] with n hr' he hbound
  have hm (s) (W : Allowed P s) (a : P.menu.A) :
      |W.automatic d n a / W.referenceGain n - 1| ≤ min δ (1/2) := by
    obtain ⟨hp, hh⟩ := he s W _ W.limit (fun _ => a) (fun _ => a)
    unfold Allowed.automatic Allowed.data
    rw [GainData.at_entry _ _ _ _ _ hp]
    exact hh
  refine ⟨⟨δ, hr', c/2, 2*C, by positivity, by positivity, ?_, ?_, ?_⟩⟩
  · intro s W a
    exact (he s W _ W.limit (fun _ => a) (fun _ => a)).1
  · exact fun s W a => (hm s W a).trans (min_le_left _ _)
  · intro s W a
    have h := abs_le.mp ((hm s W a).trans (min_le_right _ _))
    have hp := hr'.positive s W
    have hl := (le_div_iff₀ hp).mp
      (show 1/2 ≤ W.automatic d n a / W.referenceGain n by linarith only [h.1])
    have hu := (div_le_iff₀ hp).mp
      (show W.automatic d n a / W.referenceGain n ≤ 2 by linarith only [h.2])
    exact ⟨by linarith only [hl, (hbound s W).1], by linarith only [hu, (hbound s W).2]⟩

namespace Certified

variable (C : P.Certified d n)

include C in
theorem run (W : Allowed P s) (a : P.menu.A) :
    ∃ O : Orbit P s n, O.state 0 = W ∧ O.Automatic d a :=
  C.ready.exists_run (fun _ V => V.automatic d n a) (fun m V => C.close m V a) W

include C in
theorem analytic (W : Allowed P s) (a : P.menu.A) :
    AnalyticAt ℝ (GainData.gain p P.menu.mark (fun _ => a)) (W.data d n a) :=
  GainData.gain_analytic _ _ _ (Instrument.entry_positive _ _ _) (C.second s W a)

include C in
theorem transition_analytic (W : Allowed P s) (a : P.menu.A) (i : P.menu.I)
    (x : Response.Block.Table n P.menu.A) (b : P.menu.A) :
    AnalyticAt ℝ (fun u : GainData d n P.menu.A =>
      ((P.menu.rule i).block n (GainData.gain p P.menu.mark (fun _ => a) u) P.menu.mark x).mass b)
      (W.data d n a) :=
  GainData.block_analytic _ _ _ (Instrument.entry_positive _ _ _) (C.second s W a) _ _ _

end Certified
end Protocol
end UniqueCFT.Report
end
