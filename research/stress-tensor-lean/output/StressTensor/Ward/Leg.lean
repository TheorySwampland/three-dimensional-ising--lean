module

public import StressTensor.Ward.Scale
public import StressTensor.Ward.Removal
public import StressTensor.Ward.Telescope
public import StressTensor.Affine.Order
public import StressTensor.Affine.Jensen

/-! A magnetic leg carries two costs, its deterministic detector norm
and its even spin moment. Both obey the same estimate on any translated
cube, including at the boundary of the observation domain. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open UniqueCFT.Report.Response (arm arm_pos)
open StressTensor.Contact (reading reading_local Level)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)

structure Leg (ν : CriticalState) (D : Finset Site) (s k : ℕ) (w : Site → ℝ) (C : ℝ) : Prop where
  positive : 0 < C
  norm : ‖detector D (Affine.strength ν s) w‖ ≤ C
  level : Level ν (reading D w) k C

variable {ν : CriticalState} {D : Finset Site} {s k t : ℕ} {w : Site → ℝ} {A B C : ℝ}

theorem Leg.mono (h : Leg ν D s k w A) (hl : A ≤ C) : Leg ν D s k w C :=
  ⟨h.positive.trans_le hl, h.norm.trans hl, h.level.mono hl⟩

theorem centered_leg (ν : CriticalState) (hk : 0 < k) :
    ∃ C > 0, ∀ s t : ℕ, 0 < s → s ≤ t → ∀ D : Finset Site, ∀ B : ℝ, 0 < B →
      ∀ w : Site → ℝ, (∀ x ∈ D, |w x| ≤ B) → (∀ x ∈ D, x ∉ box t → w x = 0) →
        Leg ν D s k w (C * (B * (t:ℝ)^3 * arm ν t)) := by
  obtain ⟨A,hA,hg⟩ := detector_scale ν
  obtain ⟨C,_,hc⟩ := Contact.field_bound ν hk
  refine ⟨max A C,lt_max_of_lt_left hA,fun s t hs hst D B hB w hw ho => ?_⟩
  have ht := hs.trans_le hst
  have hq := arm_pos ν t
  have hp : 0 < B * (t:ℝ)^3 * arm ν t := by positivity
  have he : reading D w = reading (D ∩ box t) w := by
    funext σ
    refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
    intro x hx he
    rw [ho x hx (fun h => he (Finset.mem_inter.mpr ⟨hx,h⟩)), zero_mul]
  refine ⟨mul_pos (lt_max_of_lt_left hA) hp,(hg s t hs hst D B hB.le w hw ho).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) hp.le),?_⟩
  rw [he]
  exact (hc t ht _ Finset.inter_subset_right B hB.le w
    (fun x hx => hw x (Finset.mem_inter.mp hx).1)).mono
      (mul_le_mul_of_nonneg_right (le_max_right ..) hp.le)

theorem Leg.translate (o : Site) (hs : 0 < s)
    (h : Leg ν (D.image (· - o)) s k (fun x => w (x+o)) C) :
    Leg ν D s k w C := by
  have hi : Set.InjOn (fun i : Site => i-o) (↑D : Set Site) :=
    fun _ _ _ _ he => by simpa using he
  refine ⟨h.positive,?_,⟨⟨D,reading_local D w⟩,h.positive.le,?_⟩⟩
  · have he : ‖detector D (Affine.strength ν s) w‖^2 =
        ‖detector (D.image (· - o)) (Affine.strength ν s) (fun x => w (x+o))‖^2 := by
      rw [detector_sq ν D hs,detector_sq ν _ hs,Finset.sum_image hi]
      simp only [sub_add_cancel]
    exact le_of_sq_le_sq (he.trans_le (pow_le_pow_left₀ (norm_nonneg _) h.norm _)) h.positive.le
  let S := D.image (· - o)
  let G := reading S (fun x => w (x+o))
  have hg : SpinLocal S (fun σ => (G σ^k)^2) :=
    fun σ τ e => by simp only [G,reading_local S (fun x => w (x+o)) σ τ e]
  have he : shiftReading o G = reading D w := by
    funext σ
    unfold shiftReading G reading S
    rw [Finset.sum_image hi]
    simp only [sub_add_cancel, spinValue]
  refine Eq.trans_le ?_ h.level.power
  rw [← he]
  exact hg.integral_translate ν o

theorem leg_bound (ν : CriticalState) (hk : 0 < k) :
    ∃ C > 0, ∀ s t : ℕ, 0 < s → s ≤ t → ∀ (D : Finset Site) (o : Site) (B : ℝ), 0 < B →
      ∀ w : Site → ℝ, (∀ x ∈ D, |w x| ≤ B) →
        (∀ x ∈ D, t < latticeRadius (x-o) → w x = 0) →
          Leg ν D s k w (C * (B * (t:ℝ)^3 * arm ν t)) := by
  obtain ⟨C,hC,h⟩ := centered_leg ν hk
  refine ⟨C,hC,fun s t hs hst D o B hB w hw ho => Leg.translate o hs
    (h s t hs hst _ B hB _ ?_ ?_)⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    simpa only [sub_add_cancel] using hw y hy
  intro x hx he
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rw [sub_add_cancel]
  exact ho y hy (lt_of_not_ge (fun h' => he (mem_box_iff_latticeRadius_le.mpr h')))

end StressTensor.Ward
end
