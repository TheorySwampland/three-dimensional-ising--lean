module

public import UniqueCFT.Lattice.Report.Speed.Reverse
import Mathlib.Tactic.Linarith

/-! Finite posterior calculations are continuous on the radial space.
Uniform inequalities on actual calibrated steps pass to every point
of the compact input domain, including fixed points on its boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open Filter QFTModel.Ising3D Speed Real
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n s j m k : ℕ} {w : Weight} {a : P.menu.A}
    (D : Step P n w a)
    {u : Space P.menu.A} {x : Site → P.menu.A}
    {f : (Site → P.menu.A) → ℝ} {S : Finset Site} {C : ℝ}

def inputs : Set (Space P.menu.A) :=
  closure {v | ∃ (s : ℕ) (W : Allowed P s) (Y : Allowed P (s*n)),
    D.Realized W Y ∧ v = W.radial w a}

set_option synthInstance.maxHeartbeats 100000 in
theorem inputs_region : D.inputs ⊆ P.region w := by
  refine closure_minimal ?_ (P.region_compact w).isClosed
  rintro _ ⟨_,W,_,_,rfl⟩
  exact W.radial_mem w a

theorem domain_le (hu : u ∈ D.inputs) {F : Space P.menu.A → ℝ} (hf : Continuous F)
    (h : ∀ {s : ℕ} {W : Allowed P s} {Y : Allowed P (s*n)},
      D.Realized W Y → F (W.radial w a) ≤ C) : F u ≤ C := by
  refine closure_minimal ?_ (isClosed_le hf continuous_const) hu
  rintro _ ⟨_,_,_,h',rfl⟩
  exact h h'

theorem expect_continuous (j : ℕ) (x : Site → P.menu.A) {g : Space P.menu.A → (Site → P.menu.A) → ℝ}
    (hg : ∀ z, Continuous (fun v => g v z)) :
    Continuous (fun v => D.expect j x v (g v)) := by
  have : Nonempty P.menu.A := ⟨a⟩
  have ht (z) : Continuous (fun v => exp (D.logWeight j x z v)) :=
    continuous_iff_continuousAt.mpr fun v => (D.logWeight_analytic j x z v).continuousAt.rexp
  have hs : Continuous (fun v => partition (fun z => D.logWeight j x z v)) :=
    continuous_finsetSum _ fun z _ => ht z
  exact continuous_finsetSum _ fun z _ =>
    ((ht z).div hs (fun v => (partition_pos (fun z => D.logWeight j x z v)).ne')).mul
      (hg (Update.fill _ a z))

theorem fixed_continuous (j : ℕ) (x : Site → P.menu.A) (f : (Site → P.menu.A) → ℝ) :
    Continuous (fun v => D.expect j x v f) :=
  D.expect_continuous j x (g := fun _ => f) (fun _ => continuous_const)

theorem micro_continuous (j : ℕ) (x : Site → P.menu.A) (h : Space P.menu.A) (i : Site) :
    Continuous (fun v => D.microGap j x v h i) :=
  (D.fixed_continuous j x (source w a h i)).sub
    (D.fixed_continuous j (changed a x) (source w a h i))

theorem coarse_continuous (j : ℕ) (x : Site → P.menu.A) (h : Space P.menu.A) (i : Site) :
    Continuous (fun v => D.coarseGap j x v h i) := by
  have hc (y) : Continuous (fun v => D.coarse j y v h i) := by
    refine D.expect_continuous j y (g := fun v => D.response y v h i) fun z => ?_
    let t := fun l => z (Formula.offset n i l).val
    have hd : Continuous (fun v => fderiv ℝ (D.logLetter t (y i)) v) :=
      continuous_iff_continuousAt.mpr fun v => (D.logLetter_analytic t (y i) v).fderiv.continuousAt
    exact hd.clm_apply continuous_const
  exact (hc x).sub (hc _)

theorem domain_inside (hu : u ∈ D.inputs) (hk : k ≤ m) (hj : m ≤ j)
    (hc : ∀ i ∈ S, Response.Block.owner n i ∈ box k)
    (hf : Reads S f) (hb : 0 < C) (bf : ∀ z, |f z| ≤ C) :
    dist (D.expect j x u f) (D.expect m x u f) ≤
      C * (Reach.budget (k+1) (box j) (box j) + 3 * Reach.budget (k+1) (box m) (box m)) :=
  D.domain_le hu ((D.fixed_continuous _ _ _).dist (D.fixed_continuous _ _ _))
    (fun h => h.inside hk hj hc hf hb bf)

theorem domain_outside {y : Site → P.menu.A}
    (hu : u ∈ D.inputs) (hm : m ≤ j) (hxy : ∀ i ≠ 0, x i = y i)
    (hf : Reads S f) (hs : ∀ i ∈ S, i ∉ box (n*(m+3)))
    (hb : 0 < C) (bf : ∀ z, |f z| ≤ C) :
    dist (D.expect j x u f) (D.expect j y u f) ≤
      C * (3 * Reach.budget 1 (box m) (box m) / P.menu.floor^2) :=
  D.domain_le hu ((D.fixed_continuous _ _ _).dist (D.fixed_continuous _ _ _))
    (fun h => h.outside hm hxy hf hs hb bf)

end UniqueCFT.Report.Radial.Step
end
