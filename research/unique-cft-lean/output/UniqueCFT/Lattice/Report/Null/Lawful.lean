module

public import UniqueCFT.Lattice.Report.Null.Integral
public import UniqueCFT.Lattice.Report.Null.Kernel
public import UniqueCFT.Lattice.Report.Null.Stationary

/-! The resampling law of the realized continuum instrument follows
from the physical lattice tables, with the conditional rule evaluated
at the limiting radial state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open QFTModel.Ising3D Filter Radial MeasureTheory
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ k, Allowed P (s k)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {R : ℝ} [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    {w : Weight} {a : P.menu.A} {u : Space P.menu.A}

theorem Mixed.lawful (h : Mixed s W μ K) (hL : Local K R)
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u)) :
    Null.Lawful (table μ hL) (Null.kernel w u) a := by
  have : Nonempty P.menu.A := ⟨a⟩
  refine ⟨Null.kernel_continuous w u,fun S O hd _ f hf => Null.pair_mean fun g hg => ?_⟩
  let F := fun v : Space P.menu.A => fun y : Site → P.menu.A =>
    g y * Null.resample (Null.kernel w v) a S f y
  have hF : Continuous F.uncurry :=
    (hg.continuous.comp continuous_snd).mul (Null.joint_resample w a S hf)
  have hl := Null.integral_moving a (h.table_limit hL) hu F hF
  have hr := Null.integral_limit a (h.table_limit hL) (hg.continuous.mul hf)
  refine tendsto_nhds_unique (hl.congr fun j => ?_) hr
  simp only [F,Null.kernel_radial,Pi.mul_apply]
  exact Null.exterior_mean (W j) a hd hg hf

theorem Realized.lawful (h : Realized P μ K) (hL : Local K R) (w : Weight) (a : P.menu.A) :
    Null.Lawful (table μ hL) (Null.kernel w (encoded P μ K w a)) a := by
  obtain ⟨_,_,_,_,hm⟩ := h
  exact hm.lawful hL (hm.tendsto_radial w a)

theorem Fixed.lawful {i : P.menu.I} {n : ℕ} {hn : 0 < n} {Δ : ℝ}
    (h : Fixed P i μ n hn Δ K) (w : Weight) (a : P.menu.A) :
    ∃ R : ℝ, 0 < R ∧ R < P.menu.radius i ∧ ∃ hL : Local K R,
      ∃ u ∈ P.states w a, Null.Lawful (table μ hL) (Null.kernel w u) a := by
  obtain ⟨R,hR,hR',hL⟩ := h.support
  exact ⟨R,hR,hR',hL,encoded P μ K w a,(h.realized.encoded_spec w a).mem,
    h.realized.lawful hL w a⟩

theorem Realized.stationary (h : Realized P μ K) (hL : Local K R)
    (i : Site) {g : (Site → P.menu.A) → ℝ} (hg : Continuous g) :
    (∫ y, g (Projection.shift i y) ∂table μ hL) = ∫ y, g y ∂table μ hL := by
  obtain ⟨_,V,_,_,hm⟩ := h
  obtain ⟨b⟩ := (K 0).nonempty
  have ht := Null.integral_limit b (hm.table_limit hL) (hg.comp (Null.shift_continuous i))
  exact tendsto_nhds_unique (ht.congr fun j => Null.stationary (V j) b i hg)
    (Null.integral_limit b (hm.table_limit hL) hg)

end UniqueCFT.Report.Lift
end
