module

public import UniqueCFT.Entropy.SweepCompare
public import UniqueCFT.Entropy.TubeArea
public import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A connected family of moving disks. In a single step it is enough to
condition on the previous disk. A finite collection of target disks can
therefore be reached by joining sufficiently close centers in any order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Metric Filter Bornology
open scoped Topology
variable {S : Finset Site → ℝ} {b r t δ c : ℝ} {A B X Y : Set ℂ} {x y : ℂ}

/-- Region covered by the open disks centered in X. -/
def swept (r : ℝ) (X : Set ℂ) : Set ℂ := ⋃ x ∈ X, ball x r

theorem mem_swept {z : ℂ} : z ∈ swept r X ↔ ∃ x ∈ X, dist z x < r := by
  simp only [swept, mem_iUnion, mem_ball, exists_prop]

theorem ball_subset_swept (r : ℝ) (hx : x ∈ X) : ball x r ⊆ swept r X :=
  fun _ hz => mem_swept.mpr ⟨x,hx,hz⟩

theorem swept_mono (r : ℝ) (hxy : X ⊆ Y) : swept r X ⊆ swept r Y := by
  intro z hz
  obtain ⟨w,hw,hz⟩ := mem_swept.mp hz
  exact ball_subset_swept _ (hxy hw) hz

theorem swept_union (r : ℝ) (X Y : Set ℂ) :
    swept r (X ∪ Y) = swept r X ∪ swept r Y := by
  ext z
  simp only [mem_swept, mem_union]
  grind

theorem window_swept (r : ℝ) (hx : IsBounded X) : Window (swept r X) := by
  refine ⟨(isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball).measurableSet, ?_⟩
  obtain ⟨M,hM⟩ := hx.exists_norm_le
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨r + M, ?_⟩
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_swept.mp hz
  rw [← dist_zero_right]
  exact (dist_triangle z x 0).trans (add_le_add hz.le (by rw [dist_zero_right]; exact hM _ hx))

/-- Subtract a constant area rate before comparing successive sweeps. -/
def corrected (S : Finset Site → ℝ) (c : ℝ) (A : Set ℂ) : ℝ :=
  average S A - volume.real A * c

theorem corrected_le_iff (ha : Window A) (hb : Window B) (hab : A ⊆ B) :
    corrected S c B ≤ corrected S c A ↔
      average S B - average S A ≤ volume.real (B \ A) * c := by
  rw [measureReal_sdiff hab ha.measurable hb.bounded.measure_lt_top.ne, corrected, corrected, sub_mul]
  constructor <;> intro <;> linarith

/-- Attaching a neighboring disk costs at most the area of the newly swept
region times the smaller tangent-disk rate. Earlier overlaps are allowed. -/
theorem Thin.attach (ht : Thin r t δ) (h : Submodular S) (hs : TranslationInvariant S)
    (hb : SiteBound S b) (ha : Window A) (hx : ball x r ⊆ A) (hd : dist y x ≤ t) :
    corrected S (rootMean S (r-δ)) (A ∪ ball y r) ≤ corrected S (rootMean S (r-δ)) A := by
  have hw := ha.union (window_ball y r)
  rw [corrected_le_iff ha hw subset_union_left]
  have hm : Measurable (fun z : ℂ => direction (z - x)) :=
    measurable_direction.comp (measurable_id.sub_const x)
  apply average_sweep_le h hs hb ha hw subset_union_left _ hm
  intro ω
  refine ⟨fun _ => 0, ?_⟩
  intro i hi j hj
  have hi' := (mem_sites (hw.sdiff ha).bounded).mp hi
  have hl : r ≤ ‖position ω i - x‖ := by
    rw [← dist_eq_norm, ← not_lt]
    exact fun h' => hi'.2 (hx h')
  have hu : ‖position ω i - x‖ ≤ r + t := by
    have hiy : dist (position ω i) y < r := hi'.1.resolve_left hi'.2
    rw [← dist_eq_norm]
    exact (dist_triangle _ y _).trans (add_le_add hiy.le hd)
  rw [mem_shiftedSites] at hj
  have hn : j - i ≠ 0 := fun he => zero_notMem_tangentSites _ _ _ (he ▸ hj)
  rw [mem_tangentSites] at hj
  have h₁ := ht.inside (w := rotation ω.1 (embed (j-i)))
    (by rw [LinearIsometryEquiv.norm_map]; exact one_le_norm_embed hn)
    ((sub_le_self _ ht.nonneg).trans hl) hu hj
  rw [← add_sub_assoc, ← position_add, sub_add_cancel] at h₁
  apply Finset.mem_union.mpr
  left
  rw [mem_sites ha.bounded]
  exact hx (by rw [mem_ball, dist_eq_norm]; exact h₁.trans_le (sub_le_self _ ht.nonneg))

/-- A region containing the disk at x can be enlarged to include the disk
at y while staying in B and decreasing the area-corrected entropy. -/
private def Reach (S : Finset Site → ℝ) (r c : ℝ) (B : Set ℂ) (x y : ℂ) : Prop :=
  ∀ U, Window U → U ⊆ B → ball x r ⊆ U →
    ∃ V, Window V ∧ U ⊆ V ∧ V ⊆ B ∧ ball y r ⊆ V ∧ corrected S c V ≤ corrected S c U

private theorem Thin.reach (ht : Thin r t δ) (hp : 0 < t) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b)
    (hc : IsPreconnected X) (hx : x ∈ X) (hy : y ∈ X) :
    Reach S r (rootMean S (r-δ)) (swept r X) x y := by
  have step (x y : ℂ) (hy : y ∈ X) (hxy : dist y x < t) :
      Reach S r (rootMean S (r-δ)) (swept r X) x y := by
    intro U hu hU hx
    exact ⟨_,hu.union (window_ball y r),subset_union_left,
      union_subset hU (ball_subset_swept _ hy),subset_union_right,
      ht.attach h hs hb hu hx hxy.le⟩
  refine hc.induction₂' _ ?_ ?_ hx hy
  · intro u hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds u hp)]
      with v hv hd
    exact ⟨step u v hv hd, step v u hu (by rw [dist_comm]; exact hd)⟩
  · intro u v w _ _ _ huv hvw U hu hU hu'
    obtain ⟨V,hv,huv,hV,hv',h₁⟩ := huv U hu hU hu'
    obtain ⟨W,hw,hvw,hW,hw',h₂⟩ := hvw V hv hV hv'
    exact ⟨W,hw,huv.trans hvw,hW,hw',h₂.trans h₁⟩

theorem Thin.cover_finset (ht : Thin r t δ) (hp : 0 < t) (h : Submodular S)
    (hs : TranslationInvariant S) (hb : SiteBound S b) (hc : IsPreconnected X)
    (ha : Window A) (hA : A ⊆ swept r X) (hx : x ∈ X) (hax : ball x r ⊆ A)
    (F : Finset ℂ) (hF : (F : Set ℂ) ⊆ X) :
    ∃ V, Window V ∧ A ⊆ V ∧ V ⊆ swept r X ∧ swept r (F : Set ℂ) ⊆ V ∧
      corrected S (rootMean S (r-δ)) V ≤ corrected S (rootMean S (r-δ)) A := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨A, ha, Subset.rfl, hA, by simp [swept], le_rfl⟩
  | @insert y F _ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at hF
    obtain ⟨U,hu,hau,hU,hfu,h₁⟩ := ih hF.2
    obtain ⟨V,hv,huv,hV,hyv,h₂⟩ := ht.reach hp h hs hb hc hx hF.1 U hu hU (hax.trans hau)
    refine ⟨V,hv,hau.trans huv,hV,?_,h₂.trans h₁⟩
    intro z hz
    obtain ⟨w,hw,hd⟩ := mem_swept.mp hz
    rcases Finset.mem_insert.mp hw with hwy | hw
    · exact hyv (hwy ▸ hd)
    · exact huv (hfu (mem_swept.mpr ⟨w,hw,hd⟩))

end UniqueCFT.Entropy.Sweep
end
