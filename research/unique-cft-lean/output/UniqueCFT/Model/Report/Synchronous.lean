module

public import UniqueCFT.Model.Report.CalibratedOrbit
public import UniqueCFT.Lattice.Report.Lift.Successor

/-! Two microscopic input sequences over exactly the same widths
can be compared by the real contraction. At two fixed codes the
comparison can be restarted at any depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D Radial Restart
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {μ : FieldLaw} {good : ℕ → Prop} {Δ d : ℝ} {u v : Space P.menu.A}

set_option synthInstance.maxHeartbeats 100000

def Synchronous (P : Protocol ν p) (w : Weight) (a : P.menu.A) (μ : FieldLaw)
    (u v : Space P.menu.A) (d : ℝ) : Prop :=
  ∃ (s : ℕ → ℕ) (W V : ∀ j, Allowed P (s j)), Width ν p μ s ∧
    Tendsto (fun j => (W j).radial w a) atTop (𝓝 u) ∧
    Tendsto (fun j => (V j).radial w a) atTop (𝓝 v) ∧
    ∀ j, Strong (W j) (V j) d

theorem advance_limit (B : BlockMap P n w a D.slot D.parameter)
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {Y : ∀ j, Allowed P (s j*n)}
    (hu : Tendsto (fun j => (W j).radial w a) atTop (𝓝 u))
    (hy : ∀ j, D.Realized (W j) (Y j)) :
    Tendsto (fun j => (Y j).radial w a) atTop (𝓝 (B.step u)) := by
  have h (j : ℕ) := B.actual (hy j).1 (hy j).2
  have hm := B.compact.isClosed.mem_of_tendsto hu (.of_forall fun j => (h j).1)
  exact ((B.uniform.continuousOn u hm).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,.of_forall fun j => (h j).1⟩)).congr fun j => (h j).2

theorem Synchronous.advance (h : Synchronous P w a μ u v d) (hs : Sound D μ Δ good)
    (B : BlockMap P n w a D.slot D.parameter) (hd : 0 < d) :
    Synchronous P w a μ (B.step u) (B.step v) (d/2) := by
  obtain ⟨s,W,V,hw,hu,hv,h'⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.stable (hw.next hs.scale D.positive))
  let t := fun j : ℕ => j+N
  have ht : Tendsto t atTop atTop := tendsto_add_atTop_nat N
  have hb (j) := hN (t j) (Nat.le_add_left N j)
  choose Y hy using fun j => hs.advance (hb j).1 (hb j).2 (W (t j))
  choose Z hz using fun j => hs.advance (hb j).1 (hb j).2 (V (t j))
  refine ⟨fun j => s (t j)*n,Y,Z,(hw.comp ht).next hs.scale D.positive,
    advance_limit (W := fun j => W (t j)) B (hu.comp ht) hy,
    advance_limit (W := fun j => V (t j)) B (hv.comp ht) hz,?_⟩
  intro j
  exact hs.contraction.strong (hb j).1 (hb j).2 (hy j).1 (hz j).1
    (hy j).2 (hz j).2 (h' (t j)) hd

theorem Synchronous.fixed_equal (h : Synchronous P w a μ u v 2) (hs : Sound D μ Δ good)
    (B : BlockMap P n w a D.slot D.parameter) (hu : B.step u = u) (hv : B.step v = v) :
    u = v := by
  have he (j : ℕ) : Synchronous P w a μ u v (error j) := by
    induction j with
    | zero => simpa only [error,pow_zero,mul_one] using h
    | succ j ih =>
      rw [error_succ]
      simpa only [hu,hv] using ih.advance hs B (error_pos j)
  apply eq_of_dist_eq_zero
  apply le_antisymm _ dist_nonneg
  by_contra! hn
  obtain ⟨δ,hδ,hr⟩ := uniform_radial P w (half_pos hn)
  obtain ⟨η,hη,hq⟩ := uniform_q P hδ
  obtain ⟨k,hk⟩ := (error_limit.eventually_le_const hη).exists
  obtain ⟨_,_,_,_,h₁,h₂,h₃⟩ := he k
  apply (half_lt_self hn).not_ge
  refine le_of_tendsto (h₁.dist h₂) (.of_forall fun j => ?_)
  exact hr (hq (fun z b => ((h₃ j).letter (error_pos k) z b).trans hk) a)

end UniqueCFT.Report.Lift
end
