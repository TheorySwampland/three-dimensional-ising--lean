module

public import StressTensor.Affine.Exchange.Covariance
public import StressTensor.Affine.Exchange.Column
public import StressTensor.Affine.Cube

/-! The row center is used as the grid offset. After summing over
offsets each row occurs once. A symmetric restriction to row centers
around the column is thus compatible with inversion. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open UniqueCFT.Report.Spatial (Cube)
open UniqueCFT.Report.Response.Block (owner)
open StressTensor.Local (doubleIncrement double_apply)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {ν : CriticalState} {D : Finset Site}

theorem average_zero {L : Finset ι → Reading} (hL : ∀ P, SpinLocal D (L P))
    (hz : ∀ P, (∫ σ, L P σ ∂ν.val.toMeasure) = 0) (i : ι) :
    (∫ σ, averageIncrement L i σ ∂ν.val.toMeasure) = 0 := by
  have he := average_center ν D hL i (fun _ => true)
  simp only [hz, sub_zero] at he
  exact sub_eq_self.mp he.symm

theorem double_zero {L : Finset ι → Finset κ → Operator}
    (hL : ∀ P Q v, SpinLocal D (L P Q v))
    (hz : ∀ P Q v, (∫ σ, L P Q v σ ∂ν.val.toMeasure) = 0)
    (i : ι) (j : κ) (u : Speed) : (∫ σ, doubleIncrement L i j u σ ∂ν.val.toMeasure) = 0 := by
  rw [double_apply, doubleIncrement]
  exact average_zero (fun P => average_local D (fun Q => hL P Q u) j)
    (fun P => average_zero (fun Q => hL P Q u) (fun Q => hz P Q u) j) i

theorem symmetric_box (r : ℕ) (x : Site) : x ∈ box r ↔ -x ∈ box r :=
  (Cube.negative.mem_box r x).symm

def reflectedSite (r : ℕ) : Equiv.Perm ↥(box r) := negIndex _ (symmetric_box r)

variable {r s t : ℕ} {x y : Site}

/-- No parity ambiguity at half cells for odd side length. -/
theorem owner_neg (hs : Odd s) (x : Site) : owner s (-x) = -owner s x :=
  owner_cube Cube.negative hs x

theorem centers_neg (r : ℕ) (hs : Odd s) (hy : y = -x) (z : Site) :
    z ∈ centers (box r) s x ↔ -z ∈ centers (box r) s y := by
  subst y
  simp only [centers, Finset.mem_insert, Finset.mem_image, neg_eq_zero]
  apply or_congr_right
  constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨-i, (symmetric_box _ _).mp hi, ?_⟩
    rw [show -i - -x = -(i-x) by abel, owner_neg hs]
  · rintro ⟨i, hi, h⟩
    refine ⟨-i, (symmetric_box _ _).mp hi, ?_⟩
    rw [show -i - x = -(i - -x) by abel, owner_neg hs, h, neg_neg]

def reflectedLabel (r : ℕ) (hs : Odd s) (hy : y = -x) :
    Label (box r) s x ≃ Label (box r) s y :=
  Equiv.subtypeEquiv (Equiv.neg Site) (centers_neg r hs hy)

theorem reflected_origin (r : ℕ) (hs : Odd s) (hy : y = -x) :
    reflectedLabel r hs hy (origin (box r) s x) = origin (box r) s y :=
  Subtype.ext (neg_zero : -(0 : Site) = 0)

theorem reflected_label (r : ℕ) (hs : Odd s) (hy : y = -x) (i : ↥(box r)) :
    label (box r) s y (reflectedSite r i) = reflectedLabel r hs hy (label (box r) s x i) := by
  apply Subtype.ext
  change owner s (-i.val - y) = -owner s (i.val-x)
  rw [hy, show -i.val - -x = -(i.val-x) by abel, owner_neg hs]

/-- Shifted rows of the first grid against the central column of the second. -/
def gridEntry (ν : CriticalState) (r s t : ℕ) (b : ℝ) (A : Tensor) (x : Site) : Reading :=
  doubleIncrement (grid ν (box r) (fun _ => b) (label (box r) s x) (label (box r) t 0))
    (origin (box r) s x) (origin (box r) t 0) (velocity A 0)

theorem gridEntry_reflect (ν : CriticalState) (r : ℕ) (hs : Odd s) (ht : Odd t)
    (b : ℝ) (A : Tensor) (x : Site) (σ : SpinConfiguration) :
    gridEntry ν r s t b A x (σ ∘ Neg.neg) = gridEntry ν r s t b A (-x) σ := by
  have hy : (0 : Site) = -0 := neg_zero.symm
  have he := grid_inversion ν (fun _ => b) (symmetric_box r) A
    (label (box r) s x) (label (box r) t 0) (label (box r) s (-x)) (label (box r) t 0)
    (reflectedLabel r hs rfl) (reflectedLabel r ht hy)
    (reflected_label r hs rfl) (reflected_label r ht hy)
    (origin (box r) s x) (origin (box r) t 0) σ
  rw [reflected_origin, reflected_origin] at he
  exact he

/-- A local column of rows indexed by a symmetric lattice box. -/
theorem grid_column (ν : CriticalState) (r : ℕ) (hs : Odd s) (ht : Odd t)
    (b : ℝ) (A : Tensor) (L : ℕ) :
    LocalColumn ν r 0 (fun i : ↥(box L) => i.val)
      (fun i => gridEntry ν r s t b A i.val) := by
  constructor
  · intro i
    rw [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate_zero]
    exact double_local _ (grid_local _ _ _ _ _) _ _ _
  · intro i
    exact grid_even _ _ _ _ _ _ _
  · intro i
    exact double_zero (grid_local _ _ _ _ _) (fun _ _ v => centered_mean _ _ _ _ v) _ _ _
  · refine ⟨reflectedSite L, fun i => ?_, fun i σ => ?_⟩
    · change -i.val = _
      rw [zero_sub, zero_add]
    simp only [zero_sub,zero_add]
    exact gridEntry_reflect ν r hs ht b A i.val σ

end StressTensor.Affine.Exchange
end
