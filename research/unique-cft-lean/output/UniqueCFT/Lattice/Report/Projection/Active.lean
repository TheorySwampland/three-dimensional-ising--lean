module

public import UniqueCFT.Lattice.Report.Lift.FiniteBack
import Mathlib.Tactic.Linarith

/-! Effective input cells of a block observation. Only a strict
interior subset of its geometric cell is needed. Thus a localized
letter perturbation can touch fewer outputs than the set of owners
of its support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Projection

open QFTModel.Ising3D Filter Lift Response.Block Radial
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {O S T : Finset Site} {z j : Site}

def active (z : Site) : Finset Site :=
  (D.rule.active n).image (fun i => (Formula.offset n z i).val)

def inputs (O : Finset Site) : Finset Site := O.biUnion (active D)

def touched (S : Finset Site) : Finset Site :=
  (S.image (owner n)).filter (fun z => ∃ j ∈ S, j ∈ active D z)

theorem active_subset (z : Site) : active D z ⊆ Seam.cell n z := by
  intro j hj
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
  exact (Formula.offset n z k).property

theorem inputs_subset (O : Finset Site) : inputs D O ⊆ cells n O := by
  intro j hj
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨z,hz,active_subset D z ha⟩

theorem inputs_mono (ho : S ⊆ T) : inputs D S ⊆ inputs D T := by
  intro j hj
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨z,ho hz,ha⟩

theorem mem_touched : z ∈ touched D S ↔ ∃ j ∈ S, j ∈ active D z := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨k,hk,hk'⟩
  exact Finset.mem_image.mpr ⟨k,hk,owner_eq D.positive (active_subset D z hk')⟩

theorem touched_le (S : Finset Site) : touched D S ⊆ S.image (owner n) :=
  Finset.filter_subset _ _

include D in
theorem owner_cover (ho : S.image (owner n) ⊆ O) : S ⊆ cells n O :=
  fun j hj => Finset.mem_biUnion.mpr
    ⟨owner n j,ho (Finset.mem_image_of_mem _ hj),owner_mem D.positive j⟩

theorem separate_inputs (O S : Finset Site) :
    Disjoint (S ∪ inputs D (touched D S)) (inputs D (O \ touched D S)) := by
  refine Finset.disjoint_left.mpr fun j hj hj' => ?_
  obtain ⟨z,hz,ha⟩ := Finset.mem_biUnion.mp hj'
  apply (Finset.mem_sdiff.mp hz).2
  rcases Finset.mem_union.mp hj with hs|hs
  · exact (mem_touched D).mpr ⟨j,hs,ha⟩
  obtain ⟨q,hq,hq'⟩ := Finset.mem_biUnion.mp hs
  exact (Seam.cell_unique (active_subset D q hq') (active_subset D z ha)) ▸ hq

theorem factor_reads (u : Space P.menu.A) (O : Finset Site) (x : Site → P.menu.A) :
    Reads (inputs D O) (factor D u O x) := by
  intro y z hyz
  refine Finset.prod_congr rfl fun j hj => ?_
  exact D.rule.reads n (D.gain u) P.menu.mark (x j) _ _ fun k hk =>
    hyz _ (Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_image_of_mem _ hk⟩)

def Buffer (P : Protocol ν p) (i : P.menu.I) (n : ℕ) : Prop :=
  ∀ j ∈ (P.menu.rule i).active n,
    ‖latticePoint (n:ℝ)⁻¹ j.val‖ + 4/(n:ℝ) ≤ P.menu.radius i

private theorem clear (P : Protocol ν p) (i : P.menu.I) (k : (P.menu.rule i).I) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Site, weight n ((P.menu.rule i).test k) j ≠ 0 →
      ‖latticePoint (n:ℝ)⁻¹ j‖ + 4/(n:ℝ) ≤ P.menu.radius i := by
  let F := P.menu.rule i
  by_cases h : (tsupport ⇑(F.test k)).Nonempty
  · obtain ⟨x,hx,hmax⟩ := (F.interior k).1.isCompact.exists_isMaxOn h continuous_norm.continuousOn
    have hx' : ‖x‖ < P.menu.radius i := by
      simpa only [Metric.mem_ball,dist_zero_right] using (F.interior k).2 hx
    have ht : Tendsto (fun n : ℕ => (4:ℝ)/n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [ht.eventually_le_const (sub_pos.mpr hx')] with n hn j hj
    exact (add_le_add (hmax (subset_tsupport _ hj)) hn).trans_eq (by ring)
  exact .of_forall fun n j hj => (h ⟨latticePoint (n:ℝ)⁻¹ j,subset_tsupport _ hj⟩).elim

theorem eventual_buffer (P : Protocol ν p) :
    ∀ᶠ n : ℕ in atTop, ∀ i, Buffer P i n := by
  apply eventually_all.mpr
  intro i
  filter_upwards [eventually_all.mpr (clear P i)] with n hc j hj
  obtain ⟨k,hk⟩ := (Finset.mem_filter.mp hj).2
  exact hc k _ hk

theorem active_distance (hb : Buffer P D.slot n) (h : j ∈ active D z) :
    dist (latticePoint (n:ℝ)⁻¹ j) (latticePoint 1 z) + 4/(n:ℝ) ≤ P.menu.radius D.slot := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  have he : latticePoint (n:ℝ)⁻¹ (Formula.offset n z i).val - latticePoint 1 z =
      latticePoint (n:ℝ)⁻¹ i.val := by
    have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr D.positive
    change latticePoint _ (i.val + n • z) - _ = _
    funext k
    simp only [latticePoint,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
    simp only [nsmul_eq_mul,Int.cast_mul,
      Int.cast_natCast,Int.cast_add,one_mul,mul_add,← mul_assoc,inv_mul_cancel₀ hn.ne']
    ring
  rw [dist_eq_norm,he]
  exact hb _ hi

end UniqueCFT.Report.Projection
end
