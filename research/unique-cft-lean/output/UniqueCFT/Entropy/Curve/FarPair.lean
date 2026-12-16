module

public import UniqueCFT.Entropy.Curve.Separated
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Entropy.Planar.Diagonal.Hull

/-! A separated unbounded endpoint need not be exactly dual after
truncation. To bound any bounded part of it from above, approximate
the complementary side from within and enlarge just that part. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open PulseWord.Algebra Set Filter Metric Isolated Pulse Geometry.Wedge
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {N : ℕ → ℝ} {S : Finset Site → ℝ}
    {U V X Z : Set ℂ}

theorem Exact.outside {P : Net H} (h : Exact (planeNet P) Z) :
    Exact (planeNet P) (closure Z)ᶜ := by
  have hi : interior Z ⊆ (closure (closure Z)ᶜ)ᶜ := by
    rw [← interior_eq_compl_closure_compl]
    exact interior_mono subset_closure
  have hm : planeNet P Z ≤ planeNet P (closure (closure Z)ᶜ)ᶜ := by
    have he : planeNet P Z = planeNet P (interior Z) := by simp only [planeNet,interior_interior]
    rw [he]
    exact planeNet_monotone P hi
  exact (anti hm).trans ((anti h).trans_eq (VonNeumannAlgebra.commutant_commutant _))

theorem exterior_finite (v : Vacuum Ω) (hm : PlanarLocal M) (hf : ExteriorFinite Ω M)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : Disjoint (closure U) (closure V)) :
    FiniteInfo Ω (M U) (M V) := by
  let A := (closure V)ᶜ
  have hi : closure U ⊆ A := fun _ hz => disjoint_left.mp hd hz
  exact (hf _ _ hu hb isClosed_closure.isOpen_compl
    (hn.mono (subset_closure.trans hi)) hi).mono v.unit le_rfl
      (hm.locality (disjoint_left.mpr fun _ hv ha => ha (subset_closure hv)))

theorem UpperAt.exterior (h : UpperAt S N Ω M U) (v : Vacuum Ω)
    (hm : PlanarLocal M) (hg : OpenLimit M) (hf : ExteriorFinite Ω M)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hn : U.Nonempty)
    (hd : Disjoint (closure U) (closure V)) (he : Exact M V)
    (hx : Window X) (hi : X ⊆ V) {y : ℝ} (hy : mutualInfo Ω (M U) (M V) < y) :
    ∀ᶠ n in atTop, pairMean S (N n) U X < y := by
  let A := (closure V)ᶜ
  have hj : closure U ⊆ A := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨W,hW,hw,ha,hne,hs,ht⟩ := open_exhaustion isClosed_closure.isOpen_compl
    (hn.mono (subset_closure.trans hj)) hb.isCompact_closure hj
  have hco := hg.exterior_info hm.isotone v (hm.matrix _ hu hb) hW hw ha
    (subset_closure.trans (hs 0)) (hf _ _ hu hb (hw 0) (hne 0) (hs 0))
  rw [← he.eq hm] at hy
  obtain ⟨i,hi'⟩ := (hco.eventually_lt_const hy).exists
  have hX : closure X ⊆ (closure (W i))ᶜ := fun _ hx hw => ht i hw (closure_mono hi hx)
  obtain ⟨d,hd',hl⟩ := hx.bounded.isCompact_closure.exists_thickening_subset_open
    isClosed_closure.isOpen_compl hX
  rw [thickening_closure] at hl
  let Y := thickening (d/2) X
  have hY : closure Y ⊆ (closure (W i))ᶜ :=
    (thickening_inside hd' (half_lt_self hd') X).trans hl
  have hD : Disjoint (closure Y) (closure U) :=
    disjoint_left.mpr fun _ hy hu => hY hy (subset_closure (hs i hu))
  have hm' : M Y ≤ (M (W i)).commutant := hm.locality
    (disjoint_left.mpr fun _ h₁ h₂ => hY (subset_closure h₁) (subset_closure h₂))
  have hy' : mutualInfo Ω (M Y) (M U) < y := by
    rw [mutual_swap v.unit (hm.locality (hD.mono subset_closure subset_closure))]
    exact ((hf _ _ hu hb (hw i) (hne i) (hs i)).mutual_mono v.unit hm').trans_lt hi'
  filter_upwards [h hx isOpen_thickening hx.bounded.thickening
    (closure_subset_thickening (half_pos hd') X) hD y hy'] with n h'
  simpa only [pairMean,Geometry.mutualInfo,add_comm,union_comm] using h'

def truncate (V : Set ℂ) (j : ℕ) := ball (0:ℂ) (j:ℝ) ∩ V

theorem truncate_monotone (V : Set ℂ) : Monotone (truncate V) :=
  fun _ _ h => inter_subset_inter (ball_subset_ball (Nat.cast_le.mpr h)) Subset.rfl

theorem truncate_union (V : Set ℂ) : ⋃ j, truncate V j = V := by
  apply Subset.antisymm (iUnion_subset fun _ => inter_subset_right)
  intro z hz
  obtain ⟨j,hj⟩ := exists_nat_gt ‖z‖
  exact mem_iUnion.mpr ⟨j,mem_ball_zero_iff.mpr hj,hz⟩

theorem exterior_approximable [TopologicalSpace.SeparableSpace H]
    (hm : PlanarLocal M) (hg : OpenLimit M) (hv : IsOpen V) : Approximable (M V) := by
  have ho (j) : IsOpen (truncate V j) := isOpen_ball.inter hv
  refine approximable_of_limitHull (S := fun j => M (truncate V j))
    (fun j => hm.matrix _ (ho j) (isBounded_ball.subset inter_subset_left))
    (fun _ => hm.isotone inter_subset_right) ?_
  refine (congrArg M (truncate_union V)).symm.le.trans ?_
  exact hg _ (truncate_monotone V) ho _ fun j => limitHull.eventual
    ((eventually_ge_atTop j).mono fun _ hj => hm.isotone (truncate_monotone V hj))

end UniqueCFT.Entropy.Sweep.Curve
end
