module

public import UniqueCFT.Lattice.Report.Spatial.Cells
public import UniqueCFT.Lattice.Report.Null.RelabelMass

/-! A simultaneous action on sites and letters fixes the differences
of physical log readings at every time of a centered odd-block orbit.
Finite free cylinders are compared before taking their limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Spatial.MenuAction

open Filter MeasureTheory QFTModel.Ising3D Radial
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {G : Type} [Group G] [Fintype G] {D : Action G} {q : MenuAction D P.menu}
    {s n : ℕ} {W : Allowed P s} {g : G}

theorem Cell.log_record (h : q.Cell g W) (x : Site → P.menu.A) (m : ℕ) :
    W.logRecord (box m) ((D.relabel q.act g).table x) = W.logRecord (box m) x := by
  rw [Allowed.logRecord,Allowed.logRecord,
    ← D.spin ν g (Instrument.likelihood_local W.copies (box m) x)]
  apply congrArg Real.log
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  symm
  refine Finset.prod_bij (fun i _ => (D.motion g).site i)
    (fun _ he => (D.box_stable m g _).mpr he)
    (fun _ _ _ _ he => (D.motion g).site.injective he)
    (fun i he => ⟨_,D.box_symm m g he,Equiv.apply_symm_apply _ i⟩) (fun i _ => ?_)
  rw [D.relabel_table,D.transport_site,h.at_site]

private theorem finite_read (W : Allowed P s) (a : P.menu.A) (x : Site → P.menu.A) :
    Tendsto (fun m => W.finiteQ m a x) atTop (𝓝 (W.q a x)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (fun m => W.finiteQ_error m a x)
  simpa only [zero_div,mul_zero] using (P.tendsto_tail.div_const (P.menu.floor/2)).const_mul 2

private theorem log_delta (W : Allowed P s) (a : P.menu.A)
    (x : Site → P.menu.A) (b c : P.menu.A) :
    Tendsto (fun m => W.logRecord (box m) (Function.update x 0 b) -
      W.logRecord (box m) (Function.update x 0 c)) atTop
      (𝓝 (W.q a (Function.update x 0 b) - W.q a (Function.update x 0 c))) := by
  refine ((finite_read W a (Function.update x 0 b)).sub
    (finite_read W a (Function.update x 0 c))).congr fun j => ?_
  simp only [Allowed.finiteQ,surround_box,Function.update_eq_self,Function.update_idem,
    sub_sub_sub_cancel_right]

theorem Cell.symmetric (h : q.Cell g W) (w : Weight) (a : P.menu.A) :
    (D.relabel q.act g).Symmetric w (W.radial w a) := by
  intro x b c
  simp only [Allowed.read_radial]
  let r := D.relabel q.act g
  apply tendsto_nhds_unique (log_delta W a (r.table x) (r.letter b) (r.letter c))
  refine (log_delta W a x b c).congr fun m => ?_
  simp only [r,Null.Relabel.table_zero_change,h.log_record]

theorem orbit_symmetric (q : MenuAction D P.menu) (O : Orbit P s n) (ho : Odd n)
    (hi : ∃ i h, O.state 0 = Allowed.initial (i := i) h) (j : ℕ) (w : Weight)
    (a : P.menu.A) (g : G) :
    (D.relabel q.act g).Symmetric w ((O.state j).radial w a) :=
  (q.orbit_cell O ho hi j g).symmetric w a

end UniqueCFT.Report.Spatial.MenuAction
end
