module

public import UniqueCFT.Lattice.Report.FiniteConvergence
import Mathlib.Tactic.Linarith

/-! Pointwise convergence gives uniform convergence over the whole
exterior configuration at each site. The limiting conditional tables
retain the common probability floor and geometric modulus. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Orbit

open Filter QFTModel.Ising3D
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s n : ℕ} {O : Orbit P s n}

namespace Settles

variable (h : O.Settles)

def kernel (i : Site) (x : Site → P.menu.A) : Law P.menu.A where
  mass b := (h i x b).choose
  positive b := (half_pos P.menu.pos).trans_le (ge_of_tendsto (h i x b).choose_spec
    (.of_forall fun k => (O.state k).conditional_lower i x b))
  total := by
    have ht := tendsto_finsetSum Finset.univ (fun b _ => (h i x b).choose_spec)
    simp only [Law.total] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

theorem pointwise (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    Tendsto (fun k => ((O.state k).conditional i x).mass b) atTop (𝓝 ((h.kernel i x).mass b)) :=
  (h i x b).choose_spec

theorem lower (i : Site) (x : Site → P.menu.A) (b : P.menu.A) :
    P.menu.floor / 2 ≤ (h.kernel i x).mass b :=
  ge_of_tendsto (h.pointwise i x b) (.of_forall fun k => (O.state k).conditional_lower i x b)

theorem variation {i : Site} {x y : Site → P.menu.A} {m : ℕ}
    (hxy : ∀ j ∈ (around i m).erase i, x j = y j) (b : P.menu.A) :
    |(h.kernel i x).mass b - (h.kernel i y).mass b| ≤ P.tail m :=
  le_of_tendsto (((h.pointwise i x b).sub (h.pointwise i y b)).abs)
    (.of_forall fun k => (O.state k).variation hxy b)

theorem uniform (i : Site) (b : P.menu.A) :
    TendstoUniformly (fun k x => ((O.state k).conditional i x).mass b)
      (fun x => (h.kernel i x).mass b) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have he : 0 < ε / 3 := by positivity
  obtain ⟨m, hm⟩ := (P.tendsto_tail.eventually_lt_const he).exists
  let D := (around i m).erase i
  let lift := fun y : ↥D → P.menu.A => Instrument.overwrite D (fun _ => b) y
  have ht : ∀ᶠ k in atTop, ∀ y, dist (((O.state k).conditional i (lift y)).mass b)
      ((h.kernel i (lift y)).mass b) < ε / 3 :=
    eventually_all.mpr fun y => Metric.tendsto_nhds.mp (h.pointwise i (lift y) b) _ he
  filter_upwards [ht] with k hk x
  let y := lift (D.restrict x)
  have hxy : ∀ j ∈ D, x j = y j := fun j hj =>
    (Instrument.overwrite_val (fun _ => b) (D.restrict x) ⟨j,hj⟩).symm
  have hu := hk (D.restrict x)
  rw [Real.dist_eq] at hu ⊢
  have hv := (O.state k).variation (i := i) (n := m) hxy b
  have hw := h.variation (i := i) (m := m) hxy b
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp hu, abs_le.mp hv, abs_le.mp hw, hm]

theorem continuous (i : Site) (b : P.menu.A) :
    let _ : TopologicalSpace P.menu.A := ⊥
    Continuous (fun x => (h.kernel i x).mass b) := by
  let _ : TopologicalSpace P.menu.A := ⊥
  exact (h.uniform i b).continuous (Eventually.of_forall
    fun k => (O.state k).limit.continuous (O.state k).specification i b).frequently

end Settles

theorem Converges.uniform (h : O.Converges) (i : Site) (b : P.menu.A) :
    ∃ q : (Site → P.menu.A) → ℝ, TendstoUniformly
      (fun k x => ((O.state k).conditional i x).mass b) q atTop :=
  ⟨_, h.settles.uniform i b⟩

end UniqueCFT.Report.Orbit
end
