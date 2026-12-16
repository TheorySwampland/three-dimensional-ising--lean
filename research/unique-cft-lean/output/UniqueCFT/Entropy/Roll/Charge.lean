module

public import UniqueCFT.Entropy.Roll.Order

/-! The averaged lattice conditional mutual information can increase
only through newly exposed sites. This holds even when the terminal
disk shrinks and previously exposed sites disappear. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll

open ArcLoop Geometry Set MeasureTheory Filter Metric Real

def reading (S : Finset Site → ℝ) (P A : Set ℂ) :=
  average S A - average S (A ∪ P)

def charge (S : Finset Site → ℝ) (P : Set ℂ) (d r κ a b t : ℝ) :=
  reading S P (body d r κ a b t) - reading S P (ball (orbit d a) r)

variable {S : Finset Site → ℝ} {M d r κ a b s t δ ε : ℝ} {P A B : Set ℂ}

theorem charge_eq (S : Finset Site → ℝ) (hw : Window P) (ha : a ≤ s) :
    charge S P d r κ a b s = conditional (planeReading S) (ball (orbit d a) r)
      (body d r κ a b s) P := by
  have hu := window_ball (orbit d a) r
  have hv := body_window d r κ a b s
  rw [conditional, union_eq_self_of_subset_left (initial ha), planeReading_eq hv,
    planeReading_eq (hu.union hw), planeReading_eq hu, planeReading_eq (hv.union hw),
    charge, reading, reading]
  ring

theorem reading_mono (h : Submodular S) (hw : Window P) (ha : Window A) (hb : Window B)
    (hle : A ⊆ B) (hp : P ∩ B ⊆ A) : reading S P A ≤ reading S P B := by
  have hi : (A ∪ P) ∩ B = A := by
    refine Subset.antisymm ?_ (subset_inter subset_union_left hle)
    exact fun z hz => hz.1.elim id (fun hz' => hp ⟨hz',hz.2⟩)
  have hu : (A ∪ P) ∪ B = B ∪ P := by
    rw [union_right_comm, union_eq_self_of_subset_left hle]
  have hs := average_submodular h (ha.union hw) hb
  rw [hi, hu] at hs
  unfold reading
  linarith only [hs]

theorem reading_step (g : Gap d r) (hs : s ∈ Icc 0 (π/2)) (ht : t ∈ Icc 0 (π/2))
    (hu : Thin r ε δ) (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window P) (ha : Window A) (hb : Window B)
    (hp : P ∩ A ⊆ B) (hmn : A ∪ P ⊆ region d r 0 s) (he : B \ A ⊆ layer d r s t)
    (hc : ball (orbit d s) r ⊆ A) (hi : B \ A ⊆ ball (orbit d s) (r+ε)) :
    reading S P B - reading S P A ≤ ∫ z in B \ A, rootMean S (r-δ) - pressure S d r z := by
  have hw' := hb.sdiff ha
  have hf : IsFiniteMeasure (volume.restrict (B \ A)) :=
    isFiniteMeasure_restrict.mpr hw'.bounded.measure_lt_top.ne
  have hj : IntegrableOn (pressure S d r) (B \ A) := by
    apply Integrable.of_bound (measurable_pressure S _ _).aestronglyMeasurable M
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact pressure_bound hm _ _ _
  have hr := reading_mono h hw hb (ha.union hb) subset_union_right
    (fun _ hz => hz.2.elim (fun ht' => hp ⟨hz.1, ht'⟩) id)
  have hd := disk_le hu h hv hm ha hw' hc hi Set.disjoint_sdiff_left
  have hl := pressure_le g hs ht h hv hm (ha.union hw) hw' hmn he
  have heq : A ∪ (B \ A) = A ∪ B := by ext; simp
  rw [heq] at hd
  rw [union_right_comm, heq] at hl
  rw [integral_sub (integrable_const _) hj, setIntegral_const, smul_eq_mul]
  unfold reading at hr ⊢
  linarith only [hr, hd, hl]

theorem charge_step (g : Gap d (radius d r κ b s)) (hk : 0 < κ)
    (ha : 0 ≤ a) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) (hb : b ≤ π/2)
    (hu : Thin (radius d r κ b s) ε δ) (hne : d * (t-s) ≤ ε)
    (he : d * (t-s) ≤ radius d r κ b s - r)
    (h : Submodular S) (hv : TranslationInvariant S) (hm : SiteBound S M)
    (hw : Window P) (hp : P ⊆ region d r 0 a)
    (hi : P ∩ body d r κ a b s ⊆ ball (orbit d a) r) :
    charge S P d r κ a b t - charge S P d r κ a b s ≤
      ∫ z in body d r κ a b t \ body d r κ a b s,
        rootMean S (radius d r κ b s-δ) - pressure S d (radius d r κ b s) z := by
  rw [charge, charge, sub_sub_sub_cancel_right]
  refine reading_step g ⟨ha.trans hs, hst.trans (ht.trans hb)⟩
    ⟨ha.trans (hs.trans hst), ht.trans hb⟩ hu h hv hm hw (body_window _ _ _ _ _ _)
    (body_window _ _ _ _ _ _) (hi.trans (initial (hs.trans hst)))
    (body_le g.large hk.le ha hs (hst.trans ht) hp)
    (layer_le g.large hk.le (ha.trans hs) hst (ht.trans hb) g he) subset_union_right ?_
  intro z hz
  have hd := (orbit_dist g.large hst).trans hne
  rw [dist_comm] at hd
  exact mem_ball.mpr ((dist_triangle z _ _).trans_lt (add_lt_add_of_lt_of_le
    ((mem_ball.mp (fresh g.large he hz).1).trans_le (radius_anti g.large hk.le hst)) hd))

end UniqueCFT.Entropy.Sweep.Roll
end
