module

public import UniqueCFT.Lattice.Sharp.TileBand
public import UniqueCFT.Lattice.Mixing.GermVolume
import UniqueCFT.Lattice.Observation.CellSupport
import NonzeroQFT.AtlasUpperCubeGeometry

/-!
# A fixed-dimensional signal for an actual germ separator

On the original infinite lattice the report is a function of the
configuration inside the exact separating shell. Its geometry and
resolution depend only on the physical cover and desired accuracy.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sharp

open Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Narrow.Germ
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius box_card_cast
  mem_box_iff_latticeRadius_le)

variable {a h l η : ℝ}

/-- Actual signal on the full spin configuration. -/
def tileSignal (ν : CriticalState) (T : Finset Site) (ha : 0 < a) (hh : 0 < h) (ℓ : ℝ) :
    SpinConfiguration → EuclideanSpace ℝ ↥T :=
  readout (tileLabel T ha hh) (amplitude ν ℓ) (Observation.Gibbs.spin Subtype.val)

theorem reads_tileSignal (ν : CriticalState) (T : Finset Site) (ha : 0 < a) (hh : 0 < h)
    (ℓ : ℝ) : Transfer.Reads (sensed T a h) (tileSignal ν T ha hh ℓ) :=
  Transfer.reads_cell_readout _ _ _ (fun i => i.property)

private theorem card_bound (o : Site) (R : ℕ) (hR : 1 ≤ (R : ℝ)) (T : Finset Site)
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

theorem tile_resolution (ha : 0 < a) (hh : 0 < h) {δ : ℝ} {R : ℕ}
    (hw : h ≤ δ * (a * (R : ℝ))) (T : Finset Site) (u v : ↥(sensed T a h))
    (he : tileLabel T ha hh v = tileLabel T ha hh u) :
    (latticeRadius (u.val - v.val) : ℝ) ≤ δ * R := by
  apply (mul_le_mul_iff_right₀ ha).mp
  rw [← Observation.site_distance ha, mul_left_comm]
  exact (tileLabel_distance T ha hh u v he).trans hw

variable {a : ℕ → ℝ}

theorem radius_diverges (ha : IsVanishingMesh a) (hη : 0 < η) (hs : η < l / 10) :
    Tendsto (fun n => (radius (a n) l η : ℝ)) atTop atTop := by
  have h₀ : Tendsto a atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  have ht := (tendsto_inv_nhdsGT_zero.comp h₀).const_mul_atTop
    (show 0 < l / 2 - η / 2 by linarith)
  simp only [Function.comp_def, ← div_eq_mul_inv] at ht
  exact tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp ht)

theorem exists_band_gap (ν : CriticalState) (ha : IsVanishingMesh a)
    (hη : 0 < η) (hs : η < l / 10) {ε : ℝ} (he : 0 < ε) (i : PlaneSite) :
    ∃ (K : ℕ) (h : ℝ) (hh : 0 < h), 1 ≤ K ∧ h ≤ η / 2048 ∧ (∃ m : ℕ, h = 1 / ((m : ℝ) + 1)) ∧
      ∀ᶠ n in atTop, ∀ A T : Finset Site,
        (∀ j ∈ A, latticeRadius (j - origin (a n) l i) + gap (a n) η ≤ radius (a n) l η) →
        A ⊆ T → Transfer.shell (origin (a n) l i) (radius (a n) l η) ⊆ T →
        sensed (bandLabels l η i hh) (a n) h ⊆ T →
        Transfer.ReportGap ν T A (Transfer.shell (origin (a n) l i) (radius (a n) l η))
          (tileSignal ν (bandLabels l η i hh) (ha.1 n) hh ((radius (a n) l η : ℝ) / K)) ε := by
  have hl : 0 < l := by linarith
  have hk : 0 < ratio l η := Nat.ceil_pos.mpr (by positivity)
  obtain ⟨K, δ, R₀, hK, hδ, hR₀, h⟩ := Transfer.exists_volume_separator.{0}
    ν (ratio l η * 32) (by positivity) (show (1 : ℝ) ≤ 27 by norm_num) he
  have hK₀ : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  obtain ⟨m, hm₀⟩ := exists_nat_one_div_lt
    (show 0 < min (η / 2048) (δ * (l / 4)) by positivity)
  let b := 1 / ((m : ℝ) + 1)
  have hbw : b ≤ η / 2048 := hm₀.le.trans (min_le_left _ _)
  have hb : 0 < b := by unfold b; positivity
  let U := bandLabels l η i hb
  refine ⟨K, b, hb, hK, hbw, ⟨m, rfl⟩, ?_⟩
  filter_upwards [ha.2.eventually_le_const (show 0 < η / 8192 by positivity),
    (radius_diverges ha hη hs).eventually (eventually_ge_atTop R₀), tileLabel_surjective U ha hb]
    with n hm hR hsur
  let R := radius (a n) l η
  let d := margin (a n) η
  let r := R - 4 * d
  let o := origin (a n) l i
  have h₀ := ha.1 n
  have hr : r + 4 * d ≤ R := (Nat.sub_add_cancel (margin_radius h₀ hη hs hm).1).le
  have h₁ : (K : ℝ) * (R / (K : ℝ)) ≤ R := (mul_div_cancel₀ _ hK₀.ne').le
  have h₂ : (R : ℝ) ≤ 2 * K * (R / (K : ℝ)) := by
    rw [mul_assoc, mul_div_cancel₀ _ hK₀.ne']
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hc := card_bound o R (hR₀.trans hR) (sensed U (a n) b)
    (fun _ hj => (band_sensed h₀ hη hs hm hb hbw hj).2)
  have hw : b ≤ δ * (a n * (R : ℝ)) := (hm₀.le.trans (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (by unfold R; linarith [(radius_bounds h₀ hη hs).1]) hδ.le)
  have hgap := h o r R d hR hr (margin_radius h₀ hη hs hm).2 _ h₁ h₂
    (fun j : ↥(sensed U (a n) b) => j.val) Subtype.val_injective hc
    (fun j h₃ h₄ => ⟨⟨j, band_covers h₀ hη hs hm hb h₃ h₄⟩, rfl⟩) _ hsur
    (tile_resolution h₀ hb hw U)
  intro A T hA hAT hST hT
  refine hgap A _ T ?_ (fun _ hj => (Transfer.mem_shell.mp hj).ge) hAT hST (fun j => hT j.property)
  intro j hj
  exact Nat.le_sub_of_add_le ((Nat.add_le_add_left (margin_gap h₀ hη hm).1 _).trans (hA j hj))

end UniqueCFT.Sharp

end
