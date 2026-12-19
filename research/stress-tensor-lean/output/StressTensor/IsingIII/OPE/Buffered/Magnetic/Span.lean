module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Topology
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Estimate
import StressTensor.IsingIII.OPE.Buffered.Magnetic.Span.Grid
import Mathlib.Analysis.SpecificLimits.Basic

/-! Propagate membership in a closed subspace from a nonempty open set.
Joint analyticity of the Gram kernel near the diagonal suffices. No
analyticity or continuity of the vector-valued map is assumed. -/

@[expose] public section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter Metric
open scoped InnerProductSpace Topology

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem extend_interior (v : X → H) {p : X}
    (hk : AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℂ) (p,p))
    (M : Submodule ℂ H) (hm : IsClosed (M : Set H))
    (hp : p ∈ closure (interior {x | v x ∈ M})) :
    p ∈ interior {x | v x ∈ M} := by
  obtain ⟨C,_,r,hr,hg⟩ := analytic_grid v hk
  obtain ⟨q,hq,hpq⟩ := Metric.mem_closure_iff.mp hp r hr
  obtain ⟨δ,hδ,hnear⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  let x := q - p
  have hx : ‖x‖ ≤ r := by
    rw [show x = q - p from rfl, ← dist_eq_norm, dist_comm]
    exact hpq.le
  have hlim : Tendsto (fun n : ℕ => C * (1/2 : ℝ)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul C
  have hstep (m : ℕ) (y : X) (hy : ‖y‖ ≤ r) (hd : dist y x < 2 ^ m * δ) :
      v (p+y) ∈ M := by
    induction m generalizing y with
    | zero =>
      apply hnear
      rw [Metric.mem_ball, ← show p + x = q from add_sub_cancel p q, dist_add_left]
      simpa only [pow_zero, one_mul] using hd
    | succ m ih =>
      rw [pow_succ', mul_assoc] at hd
      change v (p+y) ∈ (M : Set H)
      rw [← hm.closure_eq]
      refine Metric.mem_closure_iff.mpr fun ε hε => ?_
      obtain ⟨n, hn, hn'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
        (hlim.eventually_lt_const hε)).exists
      obtain ⟨h,hxy,hball,hhalf⟩ := exists_grid hx hy hd n hn
      obtain ⟨w,hw,hb⟩ := hg M x h n hball
        (fun k hk => ih _ (hball k (by omega)) (hhalf k hk))
      rw [hxy] at hb
      exact ⟨w,hw,by rw [dist_eq_norm]; exact hb.trans_lt hn'⟩
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r,hr,?_⟩)
  intro y hy
  obtain ⟨m,hmy⟩ := pow_unbounded_of_one_lt (dist (y-p) x / δ) (by norm_num : (1:ℝ) < 2)
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have ha := hstep m (y-p) hy.le ((div_lt_iff₀ hδ).mp hmy)
  rw [add_sub_cancel] at ha
  exact ha

/-- Local analyticity at each diagonal point suffices on a connected
set meeting the interior of the preimage of M. -/
theorem mem_of_analytic_diagonal {U : Set X} (hc : IsPreconnected U)
    (v : X → H) (hk : ∀ p ∈ U, AnalyticAt ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℂ) (p,p))
    (M : Submodule ℂ H) (hm : IsClosed (M : Set H))
    (hn : (U ∩ interior {x | v x ∈ M}).Nonempty) : ∀ x ∈ U, v x ∈ M := by
  have hs : U ⊆ interior {x | v x ∈ M} :=
    hc.subset_of_closure_inter_subset isOpen_interior hn
      (fun _ hp => extend_interior v (hk _ hp.2) M hm hp.1)
  intro x hx
  have hmem := interior_subset (hs hx)
  exact hmem

/-- Any nonempty open part of a convex domain generates the same
closed linear span as the whole family of vectors. -/
theorem mem_of_analytic_inner {U V : Set X} (ho : IsOpen U) (hc : Convex ℝ U)
    (hv : IsOpen V) (hn : V.Nonempty) (hsub : V ⊆ U)
    (v : X → H) (hk : AnalyticOnNhd ℝ (fun z : X × X => ⟪v z.1,v z.2⟫_ℂ) (U ×ˢ U))
    (M : Submodule ℂ H) (hm : IsClosed (M : Set H)) (hmem : ∀ x ∈ V, v x ∈ M) :
    ∀ x ∈ U, v x ∈ M := by
  obtain ⟨p,hp⟩ := hn
  refine mem_of_analytic_diagonal hc.isPreconnected v (fun q hq => hk (q,q) ⟨hq,hq⟩)
    M hm ⟨p, hsub hp, ?_⟩
  exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((ho.inter hv).mem_nhds ⟨hsub hp,hp⟩) fun x hx => hmem x hx.2)

end StressTensor.IsingIII.OPE.Buffered.Magnetic
