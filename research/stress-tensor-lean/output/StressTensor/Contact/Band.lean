module

public import StressTensor.Contact.Field
public import StressTensor.Contact.Near
public import StressTensor.Agreement.Replace
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.Linarith

/-! Exact cubical shells on the original spin space. The boundaries are
half-open so each tied nearest leg can be removed by label order. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory QFTModel.Ising3D UniqueCFT.Mixing
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius mem_box_iff_latticeRadius_le)
open StressTensor.Agreement (FiniteSpin)

def band (s t : ℕ) := (box t).filter fun x => s ≤ latticeRadius x ∧ latticeRadius x < t

variable {s t l n r m : ℕ} {x : Site} {w : Site → ℝ}

@[simp] theorem mem_band : x ∈ band s t ↔ s ≤ latticeRadius x ∧ latticeRadius x < t := by
  rw [band,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mem_box_iff_latticeRadius_le.mpr h.2.le,h⟩⟩

theorem band_subset (s t : ℕ) : band s t ⊆ box t := Finset.filter_subset _ _

theorem band_mono (hs : s ≤ l) (ht : t ≤ n) : band l t ⊆ band s n :=
  fun _ hx => mem_band.mpr ⟨hs.trans (mem_band.mp hx).1,(mem_band.mp hx).2.trans_le ht⟩

theorem band_far (s t : ℕ) : ∀ x ∈ band s t, s ≤ latticeRadius x :=
  fun _ hx => (mem_band.mp hx).1

theorem band_empty (ht : t ≤ s) : band s t = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨hl,hu⟩ := mem_band.mp hx
    omega

def leg (w : Site → ℝ) (s t : ℕ) := reading (band s t) w

theorem leg_local (w : Site → ℝ) (s t : ℕ) : SpinLocal (band s t) (leg w s t) :=
  reading_local _ _

theorem leg_finite (w : Site → ℝ) (s t : ℕ) : FiniteSpin (leg w s t) :=
  ⟨_,leg_local w s t⟩

theorem leg_empty (ht : t ≤ s) (σ : SpinConfiguration) : leg w s t σ = 0 := by
  simp only [leg,reading,band_empty ht,Finset.sum_empty]

theorem leg_odd (w : Site → ℝ) (s t : ℕ) (σ : SpinConfiguration) :
    leg w s t (fun i => !(σ i)) = -leg w s t σ := by
  simp only [leg, reading, flip_spin, mul_neg, Finset.sum_neg_distrib]

theorem leg_diff (w : Site → ℝ) (hst : s ≤ t) (n : ℕ) (σ : SpinConfiguration) :
    leg w s n σ - leg w t n σ = leg w s (min t n) σ := by
  have he : band s n = band s (min t n) ∪ band t n := by
    ext x
    simp only [Finset.mem_union,mem_band]
    omega
  have hd : Disjoint (band s (min t n)) (band t n) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      ((mem_band.mp h₁).2.trans_le (min_le_left ..)).not_ge (mem_band.mp h₂).1
  unfold leg reading
  rw [he,Finset.sum_union hd,add_sub_cancel_right]

def frozen (w : Site → ℝ) (s t : ℕ) := leg (fun _ => w 0) s t

def error (w : Site → ℝ) (s t : ℕ) := leg (fun x => w x - w 0) s t

theorem freeze (w : Site → ℝ) (s t : ℕ) (σ : SpinConfiguration) :
    leg w s t σ = frozen w s t σ + error w s t σ := by
  simp only [frozen,error,leg,reading,sub_mul,Finset.sum_sub_distrib,add_sub_cancel]

theorem frozen_local (w : Site → ℝ) (s t : ℕ) :
    SpinLocal (band s t) (frozen w s t) := leg_local _ _ _

theorem frozen_cubic (w : Site → ℝ) (s t : ℕ) : CubicScalar (frozen w s t) := by
  intro a σ
  unfold frozen leg reading
  refine Finset.sum_equiv a.site (fun x => ?_) (fun _ _ => rfl)
  simp only [mem_band, cube_radius]

theorem frozen_odd (w : Site → ℝ) (s t : ℕ) (σ : SpinConfiguration) :
    frozen w s t (fun i => !(σ i)) = -frozen w s t σ := leg_odd _ s t σ

/-- All coefficients use the same magnetic multiplier and volume
factor. The second estimate controls replacing one test by a constant. -/
structure Packet (w : Fin m → Site → ℝ) (a Z M : ℝ) : Prop where
  mesh : 0 < a
  unit : 0 < Z
  constant : 1 ≤ M
  bound : ∀ i x, |w i x| ≤ Z * a^3 * M
  diff : ∀ i x, |w i x - w i 0| ≤ Z * a^3 * M * (a * latticeRadius x)

def exterior (w : Fin m → Site → ℝ) (n : ℕ) (c : Fin m → ℕ) (i : Fin m) :=
  leg (w i) (c i) n

def source (ℓ : ℝ × ℝ) (A : Tensor) (σ : SpinConfiguration) :=
  contract (latticeTensor ℓ σ 0) A

theorem source_local (ℓ : ℝ × ℝ) (A : Tensor) : SpinLocal (box 1) (source ℓ A) :=
  (template_cubic ℓ).local_contract A

def centeredCut (ν : CriticalState) (ℓ : ℝ × ℝ) (A : Tensor)
    (w : Fin m → Site → ℝ) (n s : ℕ) :=
  ∫ σ, source ℓ A σ * (∏ i, leg (w i) s n σ) ∂ν.val.toMeasure

end StressTensor.Contact
end
