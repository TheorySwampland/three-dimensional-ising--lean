module

public import UniqueCFT.Entropy.Kosaki.GermRecovery
public import UniqueCFT.Entropy.Kosaki.GermLocality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Passing a germ projection through interior exhaustion and narrow
strips. The two directions are useful for unbounded regions and for
removing the edges of a finite partition, respectively. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter Submodule
open scoped Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong transport of the record projection for every strongly moving
input converging to a vector in the bulk. -/
def GermLimit (J : E →ₗᵢ[ℝ] H) (P : Submodule ℝ E) [P.HasOrthogonalProjection]
    (Q : ℕ → Submodule ℝ H) [∀ n, (Q n).HasOrthogonalProjection] : Prop :=
  ∀ {u : ℕ → H} {x : E}, Tendsto u atTop (𝓝 (J x)) →
    Tendsto (fun n => (Q n).starProjection (u n)) atTop (𝓝 (J (P.starProjection x)))

variable {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]

theorem GermLimit.of_bounds [TopologicalSpace.SeparableSpace E] [CompleteSpace E] [CompleteSpace H]
    {D : Set E} (hd : Dense D) (hr : GermRecovery J P Q) (hl : GermLocality J P Q D) :
    GermLimit J P Q :=
  fun hu => germ_projection_tendsto hd hr hl hu

theorem GermLimit.recovery (h : GermLimit J P Q) : GermRecovery J P Q := by
  intro b hb
  simpa only [starProjection_eq_self_iff.mpr hb] using
    h (x := b) (u := fun _ => J b) tendsto_const_nhds

variable {N : ℕ → Submodule ℝ E} [∀ m, (N m).HasOrthogonalProjection]
    {L : ℕ → ℕ → Submodule ℝ H} [∀ m n, (L m n).HasOrthogonalProjection]

/-- A prediction gap vanishing on a dense family of bulk tests ensures
that the smaller pieces generate the full limiting region. -/
theorem GermLimit.generated {D : Set E} (h : GermLimit J P Q) (hd : Dense D)
    (hband : BandApproximation J Q L D) (hi : ∀ m, N m ≤ P)
    (hl : ∀ m, GermLimit J (N m) (L m)) :
    (⨆ m, N m).topologicalClosure = P := by
  apply le_antisymm
  · have hclosed : IsClosed (P : Set E) := by
      rw [show (P : Set E) = {x | P.starProjection x = x} from
        Set.ext fun _ => starProjection_eq_self_iff.symm]
      exact isClosed_eq P.starProjection.continuous continuous_id
    exact Submodule.topologicalClosure_minimal _ (iSup_le hi) hclosed
  intro b hb
  change b ∈ closure ((⨆ m, N m : Submodule ℝ E) : Set E)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := hband.fixed hd b (half_pos hε)
  have ht := (h.recovery b hb).dist
    (hl m (u := fun _ => J b) (x := b) tendsto_const_nhds)
  have hg := le_of_tendsto ht (hm.mono fun _ hn => hn.le)
  rw [J.dist_map] at hg
  exact ⟨_, Submodule.mem_iSup_of_mem m ((N m).starProjection_apply_mem b),
    hg.trans_lt (half_lt_self hε)⟩

/-- Orthogonal projections onto increasing closed subspaces converge to
the projection onto the closure of their union. -/
theorem projection_exhaustion (hm : Monotone N) (he : (⨆ m, N m).topologicalClosure = P)
    (x : E) :
    Tendsto (fun m => (N m).starProjection x) atTop (𝓝 (P.starProjection x)) := by
  have hp : P.starProjection x ∈ closure ((⨆ m, N m : Submodule ℝ E) : Set E) :=
    show P.starProjection x ∈ (⨆ m, N m).topologicalClosure from he.symm ▸
      P.starProjection_apply_mem x
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp hp ε hε
  obtain ⟨m, hmy⟩ := (Submodule.mem_iSup_of_directed N hm.directed_le).mp hy
  filter_upwards [eventually_ge_atTop m] with n hn
  have hi : N n ≤ P := (le_iSup N n).trans
    ((⨆ m, N m).le_topologicalClosure.trans he.le)
  have ha : (N n).starProjection (P.starProjection x) = (N n).starProjection x :=
    DFunLike.congr_fun (starProjection_comp_starProjection_of_le hi) x
  rw [← ha]
  exact (projection_best _ (hm hn hmy)).trans_lt ((dist_comm _ _).trans_lt hdist)

/-- Unbounded regions are exhausted by bounded ones. The uniform far
record estimate is needed only on a dense family of compact tests. -/
theorem GermLimit.of_exhaustion {D : Set E} (hd : Dense D)
    (hm : Monotone N) (he : (⨆ m, N m).topologicalClosure = P)
    (hl : ∀ m, GermLimit J (N m) (L m))
    (hfar : ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
      ∃ u : ℕ → H, Tendsto u atTop (𝓝 (J x)) ∧ ∀ᶠ n in atTop,
        dist ((Q n).starProjection (u n)) ((L m n).starProjection (u n)) ≤ ε) :
    GermLimit J P Q := by
  intro u x hu
  refine projection_tendsto_of_dense hd ?_ hu
  intro y hy
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hδ : 0 < ε / 5 := by positivity
  obtain ⟨m, ⟨v, hv, hm'⟩, hdist⟩ := ((hfar y hy _ hδ).and
    (Metric.tendsto_nhds.mp (projection_exhaustion hm he y) _ hδ)).exists
  filter_upwards [hm', Metric.tendsto_nhds.mp hv _ hδ,
    Metric.tendsto_nhds.mp (hl m hv) _ hδ] with n hn hn' hn''
  have h₁ := projection_dist_le (Q n) (J y) (v n)
  rw [dist_comm (J y)] at h₁
  have h₂ := dist_triangle ((L m n).starProjection (v n))
    (J ((N m).starProjection y)) (J (P.starProjection y))
  rw [J.dist_map] at h₂
  refine (dist_triangle4 _ ((Q n).starProjection (v n)) ((L m n).starProjection (v n)) _).trans_lt ?_
  linarith only [h₁, h₂, hn, hn', hn'', hdist, hε]

end UniqueCFT.Entropy.Kosaki
end
