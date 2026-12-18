module

public import StressTensor.Affine.Covariance
public import StressTensor.Template
public import UniqueCFT.Lattice.Report.Spatial.CubeSpin
public import UniqueCFT.Lattice.Mixing.Parity
public import UniqueCFT.Lattice.Mirror.Translate

/-! Lattice spin reversal, arbitrary changes of origin and central
inversion. These are exact finite statements for arbitrary observation
strengths, which need not be symmetric about the origin. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Spatial (Cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)

variable {D D' : Finset Site} (ν : CriticalState) (b : Site → ℝ) (u : Site → Point 2)
    (γ : Site → ℝ)

def reindex (e : ↥D ≃ ↥D') : Space D' ≃ₗᵢ[ℝ] Space D :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e.symm

theorem reindex_apply (e : ↥D ≃ ↥D') (x : Space D') (i : ↥D) :
    reindex e x i = x (e i) := rfl

theorem select_reindex (e : ↥D ≃ ↥D') {S : Finset ↥D} {T : Finset ↥D'}
    (h : ∀ i : ↥D, i ∈ S ↔ e i ∈ T) (x : Space D') :
    select S (reindex e x) 0 = reindex e (select T x 0) := by
  ext i
  simp only [reindex_apply, select_apply, PiLp.zero_apply, h]

theorem select_map (e : ↥D ≃ ↥D') (S : Finset ↥D) (x : Space D') :
    select S (reindex e x) 0 = reindex e (select (S.map e.toEmbedding) x 0) :=
  select_reindex e (fun i => by simp) x

theorem select_neg (S : Finset ↥D) (x : Space D) :
    select S (-x) 0 = -select S x 0 := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

theorem reversal_covariance (D : Finset Site) :
    Covariance ν D D b b u u γ γ (fun σ i => !(σ i)) (LinearIsometryEquiv.neg ℝ) where
  spin h := h.integral_reversal ν
  sig σ := by
    ext i
    change b i.val * spinValue (fun z => !(σ z)) i.val = -(b i.val * spinValue σ i.val)
    rw [flip_spin, mul_neg]
  dir σ := by
    ext i
    change b i.val * change u γ (fun z => !(σ z)) i.val = -(b i.val * change u γ σ i.val)
    have h (d : Fin 3) :
        Ward.spinDifference 1 d (fun z => !(σ z)) i.val = -Ward.spinDifference 1 d σ i.val := by
      simp only [Ward.spinDifference, flip_spin]
      ring
    simp only [change, h, flip_spin, mul_neg, Finset.sum_neg_distrib]
    ring

theorem meanScore_flip (S : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b u γ S (fun z => !(σ z)) = meanScore ν D b u γ S σ :=
  (reversal_covariance ν b u γ D).mean (S := S) (S' := S) (select_neg S) σ

theorem cell_flip {ι : Type*} [DecidableEq ι] [Fintype ι] (p : ↥D → ι) (i : ι)
    (σ : SpinConfiguration) :
    cell ν D b u γ p i (fun z => !(σ z)) = cell ν D b u γ p i σ := by
  apply (reversal_covariance ν b u γ D).centered p p (Equiv.refl ι) _ i σ
  intro A x
  simpa using select_neg (visible D p A) x

/-- Shift the box and its one-step halo by a lattice vector. -/
def shiftIndex (D : Finset Site) (d : Site) : ↥D ≃ ↥(translate d D) :=
  Equiv.subtypeEquiv (Equiv.addRight d) fun x => by
    simp only [Equiv.coe_addRight, mem_translate, add_sub_cancel_right]

theorem shift_covariance (D : Finset Site) (d : Site) :
    Covariance ν D (translate d D) b (fun x => b (x - d))
      u (fun x => u (x - d)) γ (fun x => γ (x - d)) (fun σ i => σ (i + d))
      (reindex (shiftIndex D d)) where
  spin h := h.integral_translate ν d
  sig σ := by
    ext i
    change b i.val * spinValue (fun j => σ (j + d)) i.val =
      b (i.val + d - d) * spinValue σ (i.val + d)
    rw [add_sub_cancel_right]
    rfl
  dir σ := by
    ext i
    change b i.val * change u γ (fun j => σ (j + d)) i.val =
      b (i.val + d - d) * change (fun x => u (x - d)) (fun x => γ (x - d)) σ (i.val + d)
    have hp (j : Fin 3) :
        Ward.spinDifference 1 j (fun x => σ (x + d)) i.val =
          Ward.spinDifference 1 j σ (i.val + d) := by
      simp only [Ward.spinDifference, spinValue, add_right_comm i.val _ d,
        sub_add_eq_add_sub]
    simp only [change, add_sub_cancel_right, hp]
    rfl

theorem meanScore_shift (S : Finset ↥D) (d : Site) (σ : SpinConfiguration) :
    meanScore ν D b u γ S (fun j => σ (j+d)) =
      meanScore ν (translate d D) (fun x => b (x-d)) (fun x => u (x-d))
        (fun x => γ (x-d)) (S.map (shiftIndex D d).toEmbedding) σ :=
  (shift_covariance ν b u γ D d).mean (S := S) (select_map _ S) σ

def negIndex (D : Finset Site) (hD : ∀ x, x ∈ D ↔ -x ∈ D) : Equiv.Perm ↥D :=
  Equiv.subtypeEquiv (Equiv.neg Site) hD

theorem inversion_covariance (D : Finset Site) (hD : ∀ x, x ∈ D ↔ -x ∈ D) :
    Covariance ν D D b (fun x => b (-x)) u (fun x => -u (-x))
      γ (fun x => γ (-x)) (fun σ i => σ (-i)) (reindex (negIndex D hD)) where
  spin h := Cube.negative.spin ν h
  sig σ := by
    ext i
    change b i.val * spinValue (fun j => σ (-j)) i.val = b (- -i.val) * spinValue σ (-i.val)
    rw [neg_neg]
    rfl
  dir σ := by
    ext i
    change b i.val * change u γ (fun j => σ (-j)) i.val =
      b (- -i.val) * change (fun x => -u (-x)) (fun x => γ (-x)) σ (-i.val)
    have hp (j : Fin 3) :
        Ward.spinDifference 1 j (fun x => σ (-x)) i.val =
          -Ward.spinDifference 1 j σ (-i.val) := by
      have hp (x : Site) : -(i.val + x) = -i.val - x := by abel
      have hm (x : Site) : -(i.val - x) = -i.val + x := by abel
      simp only [Ward.spinDifference, spinValue, hp, hm]
      ring
    simp only [change, hp, neg_neg, Pi.neg_apply, mul_neg, neg_mul]
    rfl

theorem meanScore_inversion (hD : ∀ x, x ∈ D ↔ -x ∈ D)
    (A : Tensor) (S : Finset ↥D) (σ : SpinConfiguration) :
    meanScore ν D b (velocity A 0) 0 S (σ ∘ Neg.neg) =
      meanScore ν D (fun i => b (-i)) (velocity A 0) 0 (S.map (negIndex D hD).toEmbedding) σ := by
  have hu : (fun i => -velocity A 0 (-i)) = velocity A 0 := by
    funext i
    have he : latticePoint 1 (-i) = -latticePoint 1 i := by ext; simp [latticePoint]
    simp only [velocity, sub_zero, he, Matrix.mulVec_neg, neg_neg]
  have h := (inversion_covariance ν b (velocity A 0) 0 D hD).mean
    (S := S) (select_map _ S) σ
  rw [hu] at h
  exact h

end StressTensor.Affine
end
