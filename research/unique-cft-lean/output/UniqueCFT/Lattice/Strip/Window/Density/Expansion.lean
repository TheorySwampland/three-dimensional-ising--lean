module

public import UniqueCFT.Lattice.Strip.Window.Density.Term
import Mathlib.Tactic.Positivity

/-! Approximation of the physical density by a single fixed number of
separated factors, valid on the entire sequence of sufficiently fine
lattices. The auxiliary factor is read only on the exterior record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ) (u v : Planar.Patch)
    (hd : Disjoint (closure u.window) (closure v.window))
    {V : ℕ → Finset PlaneSite} (hv : ∀ n, u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n ⊆ V n)
    (hV : Germ.Exhausts a V)

open UniqueCFT.Transfer (germSpace bulkMap)
open Fiber

abbrev Expansion (m : ℕ) := Fin m → Term r u v hd hv

include hV in
theorem dense {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ germSpace μ Set.univ)
    {ε : ℝ} (hε : 0 < ε) : ∃ (m : ℕ) (t : Expansion r u v hd hv m),
      dist x (∑ i, (t i).vector) < ε := by
  obtain ⟨m, z, c, he⟩ := Triple.approximate μ.toMeasure (cell_le u v)
    (Interior.joined r u.window_cover v.window_cover hx) hε
  choose t ht using fun i => exists_term r u v hd hv hV (z i) (c i)
  refine ⟨m, t, ?_⟩
  have hh (i) : (t i).vector =
      c i • Triple.vector μ.toMeasure (cell_le u v) (z i) := by
    rw [Term.vector, (ht i).1, (ht i).2]
  simpa only [hh] using he

abbrev actual (n : ℕ) := (buffers r u v hd hv n).model ν

def fullVector (n : ℕ) : Lp ℝ 2 (law μ) :=
  Single.observe r n (V n) ((buffers r u v hd hv n).full (actual r u v hd hv n).D)

theorem fullVector_ae (n : ℕ) :
    fullVector r u v hd hv n =ᵐ[law μ] fun ω => d r u v hd hv n (sample r n ω) :=
  Single.observe_ae r n _ _

namespace Expansion

variable {r u v hd hv} {m : ℕ} (t : Expansion r u v hd hv m)

def H (n : ℕ) (i : Fin m) := (t i).h.finite n
def F (n : ℕ) (i : Fin m) := (t i).localFactor n

def error (n : ℕ) :=
  let M := actual r u v hd hv n
  ∑ w, M.p w * ∑ z, M.g w.1 z ^ 2 * (M.D w z - separated (H t n) (F t n) w z) ^ 2

theorem measured (n : ℕ) :
    (∑ i, (t i).measurement n) =ᵐ[law μ] fun ω =>
      separated (H t n) (F t n) ((buffers r u v hd hv n).label (sample r n ω))
        (Buffer.core (Buffer.pair r.limit.1 u v hd n) (sample r n ω)) := by
  refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => (t i).measurement n)).trans ?_
  filter_upwards [ae_all_iff.mpr fun i : Fin m =>
    Single.observe_ae r n _ ((buffers r u v hd hv n).full ((t i).fullFactor n))] with ω hω
  exact Finset.sum_congr rfl fun i _ => hω i

theorem transfer (n : ℕ) {C : ℝ} (hb : ∀ x, 1 ≤ C * d r u v hd hv n x ^ 2) :
    error t n ≤ C * dist (fullVector r u v hd hv n) (∑ i, (t i).measurement n) ^ 2 := by
  let b := buffers r u v hd hv n
  let f := separated (H t n) (F t n)
  refine (b.error_le ν hb f).trans_eq ?_
  congr 1
  let m := actual r u v hd hv n
  rw [← b.distribution_integral_sample ν (sample_law r n)
    (fun w z => (m.D w z - f w z) ^ 2), dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (fullVector r u v hd hv n) (∑ i, (t i).measurement n),
    fullVector_ae r u v hd hv n, measured t n] with ω h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq]

end Expansion

include hV in
theorem expansion {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (t : Expansion r u v hd hv m), ∀ᶠ n in atTop, Expansion.error t n ≤ δ ^ 2 := by
  obtain ⟨⟨f⟩, C, hC, hb⟩ := physical r u v hd hv hV
  obtain ⟨m, t, ht⟩ := dense r u v hd hv hV f.vector_mem
    (show 0 < δ / Real.sqrt C by positivity)
  have hs := f.strong (fullVector_ae r u v hd hv)
  have hsum := tendsto_finsetSum Finset.univ fun i _ => (t i).strong
  rw [← map_sum] at hsum
  have he := hs.dist hsum
  rw [LinearIsometry.dist_map] at he
  refine ⟨m, t, ?_⟩
  filter_upwards [hb, he.eventually (gt_mem_nhds ht)] with n hn hh
  refine (Expansion.transfer t n hn).trans ?_
  have hl := sq_le_sq₀ (show 0 ≤ Real.sqrt C * dist (fullVector r u v hd hv n)
    (∑ i, (t i).measurement n) by positivity) hδ.le
  simpa only [mul_pow, Real.sq_sqrt hC.le] using
    hl.mpr ((lt_div_iff₀' (Real.sqrt_pos.mpr hC)).mp hh).le

end Density


end UniqueCFT.StripWindow
end
