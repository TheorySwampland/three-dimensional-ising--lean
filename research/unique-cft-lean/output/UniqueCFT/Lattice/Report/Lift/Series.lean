module

public import UniqueCFT.Lattice.Report.Lift.Simplex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A sequence of exactly implementable continuous sensors converges
to any eligible local kernel. The strict slack is used only after
integrating the error in the limiting field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K : Kernel P.menu.A} {s : ℕ → ℕ}

structure Series (P : Protocol ν p) (i : P.menu.I) (μ : FieldLaw) (K : Kernel P.menu.A) where
  sensor : ℕ → Sensor P.menu.A
  support : ∀ j, Local (sensor j).read (P.menu.radius i)
  lower : ∀ j, Floor (sensor j).read (P.menu.floor/2)
  flip : ∀ j, Parity (sensor j).read P.menu.flip
  near : ∀ j, (∫ X, ((sensor j).read X).distance ((P.menu.rule i).sensor.read X)
    ∂μ.toMeasure) < P.menu.slack
  converges : ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => ((sensor j).read X).mass b)
    atTop (𝓝 ((K X).mass b))

theorem Eligible.series (h : Eligible P i μ K) (w : Width ν p μ s) :
    Nonempty (Series P i μ K) := by
  obtain ⟨F,hs,hl,hf,ht⟩ := h.approximate w
  let G := (P.menu.rule i).sensor
  have hv : Tendsto (fun j => ∫ X, ((F j).read X).distance (G.read X) ∂μ.toMeasure)
      atTop (𝓝 (∫ X, (K X).distance (G.read X) ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun j => (sensor_distance (F j) G).aestronglyMeasurable) (integrable_const 2)
      (fun j => .of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs]; exact distance_bound _ _
    filter_upwards [ht] with X hx
    exact tendsto_finsetSum _ fun b _ => ((hx b).sub_const _).abs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.eventually (gt_mem_nhds h.near))
  refine ⟨⟨fun j => F (j+N),fun _ => hs _,fun _ => hl _,fun _ => hf _,
    fun j => hN _ (Nat.le_add_left N j),?_⟩⟩
  filter_upwards [ht] with X hx b
  exact (hx b).comp (tendsto_add_atTop_nat N)

theorem Series.realize (F : Series P i μ K) (w : Width ν p μ s)
    (hi : ∀ᶠ j in atTop, P.applicable (s j) i) (k : ℕ) :
    ∀ᶠ j in atTop, ∃ Y : Allowed P (s j), Y.slot = i ∧ Matches Y (F.sensor k).read :=
  w.realize hi (F.support k) (F.lower k) (F.flip k) (F.near k)

theorem Series.record (F : Series P i μ K) (w : Width ν p μ s)
    (S : Finset Site) (x : Site → P.menu.A) :
    ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => Lift.record (F.sensor j).read S x X) atTop
      (𝓝 (Lift.record K S x X)) := by
  have hh : ∀ᵐ X ∂μ.toMeasure, ∀ z : Site, ∀ b,
      Tendsto (fun j => ((F.sensor j).read (Coupling.shift (latticePoint 1 z) X)).mass b)
        atTop (𝓝 ((K (Coupling.shift (latticePoint 1 z) X)).mass b)) :=
    ae_all_iff.mpr fun z => (Coupling.shift_preserving w.field (latticePoint 1 z))
      |>.quasiMeasurePreserving.ae F.converges
  filter_upwards [hh] with X hx
  exact tendsto_finsetProd _ fun z _ => hx z (x z)

end UniqueCFT.Report.Lift
end
