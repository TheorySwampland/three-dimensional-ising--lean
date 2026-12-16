module

public import UniqueCFT.Lattice.Report.ReverseRegion
public import UniqueCFT.Lattice.Report.Arc.OddPanel

/-! A reverse observation with the precise fine box aligned to the
outermost observed block. For odd widths it has no spare fine sites. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open Response.Block (owner owner_mem)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s j m k : ℕ} {w : Weight} {a : P.menu.A}

abbrev alignedInput (n j : ℕ) := box (n*j+n/2)

def aligned (D : Step P n w a) (j : ℕ) (x e : Site → P.menu.A)
    (u : Space P.menu.A) (f : (Site → P.menu.A) → ℝ) :=
  ((finite w e (fun _ : ↥(alignedInput n j) => a) u).observed
    ((D.instrument u).compile (alignedInput n j) a).law (box j) x).mean
      (fun z => f (Instrument.overwrite (alignedInput n j) e z))

theorem aligned_inputs {A : Type} [Fintype A] {φ : A → A} {r d : ℝ}
    (F : Formula φ r d) (hn : 0 < n) (ho : Odd n) (t : ℝ) (H : A → ℝ) (j : ℕ) :
    (F.update hn t H).inputs (box j) = alignedInput n j := by
  ext i
  rw [F.mem_inputs]
  exact ⟨fun hi => Arc.Posterior.cell_in (owner_mem hn i) hi,
    fun hi => Classical.byContradiction fun h => Arc.Posterior.cell_out ho (owner_mem hn i) h hi⟩

set_option maxHeartbeats 500000 in
theorem aligned_continuous (D : Step P n w a) (j : ℕ) (x e : Site → P.menu.A)
    (f : (Site → P.menu.A) → ℝ) : Continuous (fun v => D.aligned j x e v f) := by
  let q := fun v => finite w e (fun _ : ↥(alignedInput n j) => a) v
  let T := fun v => (D.instrument v).compile (alignedInput n j) a
  let L := fun v => (T v).probability (box j) x
  have hm (k : Site) (z : ↥(alignedInput n j) → P.menu.A) :
      Continuous (fun v => ((T v).law k z).mass (x k)) := by
    let F := D.rule
    let z' : Response.Block.Table n P.menu.A :=
      fun i => Update.fill (alignedInput n j) a z (Formula.offset n k i).val
    let b := fun l => Response.Block.U n (F.test l) P.menu.mark z'
    apply continuous_iff_continuousAt.mpr
    intro v
    exact (((F.regular (x k)).2 _).fun_comp
      ((D.analytic v).smul (analyticAt_const (v := b)))).continuousAt
  have hl (z) : Continuous (fun v => L v z) :=
    continuous_finsetProd _ fun i _ => hm i z
  have hq (z) : Continuous (fun v => (q v).mass z) :=
    continuous_iff_continuousAt.mpr fun v =>
      (analytic_mass w e z (fun _ : ↥(alignedInput n j) => a) v).continuousAt
  have hp (v) : 0 < (q v).mean (L v) :=
    (q v).mean_pos fun _ => Finset.prod_pos fun _ _ => Law.positive _ _
  simp only [aligned,Law.observed,Law.tilt_mean]
  exact (continuous_finsetSum _ fun z _ =>
    (hq z).mul ((hl z).mul (continuous_const (y := f (Instrument.overwrite _ e z))))).div
    (continuous_finsetSum _ fun z _ => (hq z).mul (hl z)) fun v => (hp v).ne'

end UniqueCFT.Report.Radial.Step
end
