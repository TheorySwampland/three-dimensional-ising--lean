module

public import UniqueCFT.Lattice.Report.Speed.InputReindex

/-! Both kinds of reverse readings have exponential decay at every
closed-domain input, with constants independent of the direction.
The resulting series representation holds on the entire domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D Response.Block Filter
open scoped Classical

theorem source_inputs_decay (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ C > (0:ℝ), ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → ∀ (h : Space P.menu.A) (k : Index n),
        Projection.Decay (w.value⁻¹^3) (C*‖h‖) (D.reverse u (source w a h k.val)) := by
  filter_upwards [w.source_decay hw] with n hn
  obtain ⟨C,hC,hc⟩ := hn
  refine ⟨C,hC,?_⟩
  intro ν p P a D u hu h k
  have hk := cell_subset n k.property
  refine D.inputs_decay hu (f := fun v => D.reverse v (source w a h k.val))
    (fun x => D.reverse_continuous x (source_boxBound w a h k.val hk)) ?_
  intro s W Y hy
  rw [hy.fine_reverse h k,←hy.2]
  exact hc hy.1 a a h k.val hk

theorem response_inputs_decay (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a),
      ∃ C ≥ (0:ℝ), ∀ {u : Space P.menu.A}, u ∈ D.inputs → ∀ h : Space P.menu.A,
        Projection.Decay (w.value⁻¹^3) (C*‖h‖)
          (fun x => D.reverse u (D.response x u h 0) x) := by
  filter_upwards [response_decay w hw] with n hn ν p P a D
  obtain ⟨C,hC,hc⟩ := hn D
  refine ⟨C,hC,?_⟩
  intro u hu h
  refine D.inputs_decay hu (f := fun v x => D.reverse v (D.response x v h 0) x)
    (fun x => D.response_continuous x h 0) ?_
  intro s W Y hy
  rw [hy.rule_reverse h]
  exact hc hy h

theorem inputs_reindex (w : Weight) (hw : w.value^3 * (3/4) < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ {ν : CriticalState} {p : NormalizationTest}
      {P : Protocol ν p} {a : P.menu.A} (D : Step P n w a) {u : Space P.menu.A},
      u ∈ D.inputs → ∀ (x : Site → P.menu.A) (h : Space P.menu.A),
        (∑' i : Site, D.fineTerm u x h i) + (∑' i : Site, D.ruleTerm u x h i) =
          (∑ k : Index n, read w x (Projection.bracket w a
            (D.reverse u (source w a h k.val)))) +
          read w x (Projection.bracket w a (fun y => D.reverse u (D.response y u h 0) y)) := by
  filter_upwards [source_inputs_decay w hw,response_inputs_decay w hw] with n hn hm
  intro ν p P a D u hu x h
  obtain ⟨_,_,hf⟩ := hn
  obtain ⟨_,_,hg⟩ := hm D
  exact congrArg₂ (· + ·) (D.fine_reindex hu x h w.cube_decay (hf D hu h))
    (D.rule_reindex hu x h w.cube_decay (hg hu h))

end UniqueCFT.Report.Radial.Step
end
