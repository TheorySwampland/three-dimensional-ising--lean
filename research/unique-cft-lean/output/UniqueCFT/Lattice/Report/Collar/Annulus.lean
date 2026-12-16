module

public import UniqueCFT.Lattice.Report.Collar.AnnulusGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform signed screening by a fixed finite list of magnetic windows
between arbitrary moving cubic radii. The support lies strictly between
the radii. The principal tests may use the entire interior and exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open Filter Metric Bornology Sharp QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius box_card_cast
  mem_box_iff_latticeRadius_le)
open scoped Topology

private theorem observed_count (o : Site) (R : ℕ) (hR : 1 ≤ (R : ℝ)) (T : Finset Site)
    (ht : ∀ i ∈ T, latticeRadius (i - o) < R) :
    (Fintype.card ↥T : ℝ) ≤ 27 * (R : ℝ)^3 := by
  have hc : T.card ≤ (box R).card := Finset.card_le_card_of_injOn (fun x => x - o)
    (fun i hi => mem_box_iff_latticeRadius_le.mpr (ht i hi).le)
    (fun _ _ _ _ h => sub_left_inj.mp h)
  rw [Fintype.card_coe]
  refine (Nat.cast_le.mpr hc).trans ?_
  refine le_trans (box_card_cast R).le ?_
  exact (pow_le_pow_left₀ (by positivity) (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq
    (by ring)

variable {a : ℕ → ℝ} {o : ℕ → Site} {r R : ℕ → ℕ} {z : Position} {x y : ℝ}

lemma radius_atTop (ha : IsVanishingMesh a) (hy : 0 < y)
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y)) :
    Tendsto (fun n => (R n : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have hb := ha.2.mul_const b
  rw [zero_mul] at hb
  filter_upwards [hb.eventually_le_const (half_pos hy),
    hR.eventually_const_le (half_lt_self hy)] with n hn hp
  exact (mul_le_mul_iff_right₀ (ha.1 n)).mp (hn.trans hp)


open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationSite norm_latticePoint_translationSite_sub_le)

def Interior (h : ℝ) (U : Finset Site) (z : Position) (x y : ℝ) : Prop :=
  ∀ k : ↥U, closure {w : Position | translationSite h w = k.val} ⊆
    {w | x < dist w z ∧ dist w z < y}

lemma tileSet_interior {q h : ℝ} (hh : 0 < h) (hu : h ≤ q/8) :
    Interior h (tileSet (bandSet_bounded z x y q) hh) z x y := by
  intro k
  obtain ⟨w, ⟨hw, hw'⟩, he⟩ := (mem_tileSet (bandSet_bounded z x y q) hh).mp k.property
  have hdist {v : Position} (hv : translationSite h v = k.val) :
      dist (latticePoint h k.val) v ≤ h := by
    rw [← hv, dist_eq_norm]
    exact norm_latticePoint_translationSite_sub_le hh v
  have hs : {v : Position | translationSite h v = k.val} ⊆
      Metric.closedBall (latticePoint h k.val) h := fun v hv =>
    Metric.mem_closedBall.mpr ((dist_comm _ _).trans_le (hdist hv))
  intro v hv
  have ha := Metric.mem_closedBall.mp (closure_minimal hs isClosed_closedBall hv)
  have ht := (dist_triangle v _ w).trans (add_le_add ha (hdist he))
  have hd := abs_le.mp ((abs_dist_sub_le v w z).trans ht)
  constructor <;> linarith

/-- The alphabet of reporting windows, their rational reciprocal
side length and the number K setting the dose are fixed before n. -/
theorem exists_interior_gap (ν : CriticalState) (ha : IsVanishingMesh a)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hx : 0 ≤ x) (hy : x < y)
    (hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x))
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (K : ℕ) (h : ℝ) (hh : 0 < h) (U : Finset Site), 1 ≤ K ∧
      (∃ m : ℕ, h = 1 / ((m : ℝ)+1)) ∧ Interior h U z x y ∧ ∀ᶠ n in atTop,
      (∀ j ∈ sensed U (a n) h, r n < latticeRadius (j-o n) ∧ latticeRadius (j-o n) < R n) ∧
      ∀ A H T : Finset Site, (∀ i ∈ A, latticeRadius (i-o n) ≤ r n) →
        (∀ j ∈ H, R n ≤ latticeRadius (j-o n)) → A ⊆ T → H ⊆ T → sensed U (a n) h ⊆ T →
        Transfer.ReportGap ν T A H
          (tileSignal ν U (ha.1 n) hh ((R n : ℝ) / K)) ε := by
  let q := (y-x)/10
  have hq : 0 < q := by unfold q; linarith
  have hy' : 0 < y := hx.trans_lt hy
  obtain ⟨k, hk⟩ := exists_nat_gt ((y+q)/q)
  have hk' : 0 < k := Nat.cast_pos (α := ℝ) |>.mp ((by positivity : 0 < (y+q)/q).trans hk)
  obtain ⟨K, δ, R₀, hK, hδ, hR₀, H⟩ := Transfer.exists_volume_separator.{0}
    ν k hk' (show (1 : ℝ) ≤ 27 by norm_num) he
  have hK' : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < min (q/8) (δ * (y/2)) by positivity)
  let h := 1 / ((m : ℝ)+1)
  have hh : 0 < h := by unfold h; positivity
  let U := tileSet (bandSet_bounded z x y q) hh
  let d (n : ℕ) := ⌊(2*q)/a n⌋₊
  have hd : Tendsto (fun n => a n * (d n : ℝ)) atTop (𝓝 (2*q)) :=
    tendsto_floor_distance ha (by positivity) tendsto_const_nhds
  have hp : 0 < q/8 := by positivity
  refine ⟨K, h, hh, U, hK, ⟨m, rfl⟩, tileSet_interior hh (hm.le.trans (min_le_left _ _)), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ho _ hp, Metric.tendsto_nhds.mp hr _ hp,
    Metric.tendsto_nhds.mp hR _ hp, Metric.tendsto_nhds.mp hd _ hp,
    (radius_atTop ha hy' hR).eventually (eventually_ge_atTop R₀),
    hR.eventually_const_le (half_lt_self hy'), tileLabel_surjective U ha hh]
      with n ho' hr' hR' hd' hb hlow hsur
  rw [Real.dist_eq] at hr' hR' hd'
  have hu : Near (a n) (o n) (r n) (R n) (d n) z x y q :=
    ⟨ha.1 n, hq, by unfold q; ring, ho'.le, hr'.le, hR'.le, hd'.le⟩
  have hv (i : Site) (hi : i ∈ sensed U (a n) h) :=
    hu.support hh (hm.le.trans (min_le_left _ _)) hi
  have hw : h ≤ δ * (a n * (R n : ℝ)) := (hm.le.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left hlow hδ.le)
  have h₁ : (K : ℝ) * (R n / (K : ℝ)) ≤ R n := (mul_div_cancel₀ _ hK'.ne').le
  have h₂ : (R n : ℝ) ≤ 2 * K * (R n / (K : ℝ)) := by
    rw [mul_assoc, mul_div_cancel₀ _ hK'.ne']
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hc := observed_count (o n) (R n) (hR₀.trans hb) (sensed U (a n) h)
    (fun i hi => (hv i hi).2)
  have hsep := H (o n) (r n) (R n) (d n) hb hu.fits (hu.aspect ((div_lt_iff₀ hq).mp hk).le)
    _ h₁ h₂ (fun j : ↥(sensed U (a n) h) => j.val) Subtype.val_injective hc
    (fun j h₃ h₄ => ⟨⟨j, hu.cover hh h₃ h₄⟩, rfl⟩) _ hsur (tile_resolution (ha.1 n) hh hw U)
  refine ⟨hv, fun A H T hi hj hk hl hm => ?_⟩
  exact hsep A H T hi hj hk hl (fun i => hm i.property)

/-- The alphabet of reporting windows, their rational reciprocal
side length and the number K setting the dose are fixed before n. -/
theorem exists_annulus_gap (ν : CriticalState) (ha : IsVanishingMesh a)
    (ho : Tendsto (fun n => latticePoint (a n) (o n)) atTop (𝓝 z))
    (hx : 0 ≤ x) (hy : x < y)
    (hr : Tendsto (fun n => a n * (r n : ℝ)) atTop (𝓝 x))
    (hR : Tendsto (fun n => a n * (R n : ℝ)) atTop (𝓝 y))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (K : ℕ) (h : ℝ) (hh : 0 < h) (U : Finset Site), 1 ≤ K ∧
      (∃ m : ℕ, h = 1 / ((m : ℝ)+1)) ∧ ∀ᶠ n in atTop,
      (∀ j ∈ sensed U (a n) h, r n < latticeRadius (j-o n) ∧ latticeRadius (j-o n) < R n) ∧
      ∀ A H T : Finset Site, (∀ i ∈ A, latticeRadius (i-o n) ≤ r n) →
        (∀ j ∈ H, R n ≤ latticeRadius (j-o n)) → A ⊆ T → H ⊆ T → sensed U (a n) h ⊆ T →
        Transfer.ReportGap ν T A H
          (tileSignal ν U (ha.1 n) hh ((R n : ℝ) / K)) ε := by
  obtain ⟨K, h, hh, U, hk, hm, _, hs⟩ := exists_interior_gap ν ha ho hx hy hr hR he
  exact ⟨K, h, hh, U, hk, hm, hs⟩

end UniqueCFT.Report.Collar
end
