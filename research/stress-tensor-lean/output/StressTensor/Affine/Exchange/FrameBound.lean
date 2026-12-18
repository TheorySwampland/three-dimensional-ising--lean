module

public import StressTensor.Affine.Exchange.Frame
public import StressTensor.Affine.Exchange.Localized
public import StressTensor.Affine.Locality.Interface

/-! The estimate for a pair of finite grids has the same constants
for all orientations and all priority-label types. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open Filter QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Response (size)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

def PairDistant (ν : CriticalState) (A : Tensor) (R : ℝ) (s t : ℕ) (c B : ℝ)
    (p q : Frame t) (m : Mode) : Prop :=
  ∀ (x y : Site), x ∈ box ⌊R/3⌋₊ → y ∈ box ⌊R/3⌋₊ →
    (x ∈ innerBox R ∨ y ∈ innerBox R) → c*R ≤ (latticeRadius (x-y) : ℝ) →
    ∀ z ∈ ({x,y} : Finset Site),
    size ν (coupled ν m s p q (outerBox R) x y (velocity A z)) ≤ B * ((t : ℝ)/R)^10

def FrameBound (ν : CriticalState) (A : Tensor) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t : ℕ in atTop, ∀ s, 0 < s → s ≤ t → t ≤ 3*s →
    ∀ (p q : Frame t) (m : Mode), RowDecay ν t B (p.row ν m s q A) ∧
    ∀ R : ℝ, 64*(t:ℝ) ≤ R → PairDistant ν A R s t c B p q m

theorem FrameBound.localized {ν : CriticalState} {A : Tensor} (h : FrameBound ν A) :
    Localized ν A := by
  intro c hc
  obtain ⟨B,hB,hb⟩ := h c hc
  obtain ⟨n,hn⟩ := eventually_atTop.mp hb
  refine ⟨B,n,1,hB,one_pos,?_⟩
  intro R s t M L hw
  have w := widths_of_admissible hw
  have ht : n ≤ t := Nat.cast_le.mp (hw.large.trans hw.ordered)
  let p (m : Mode) := axes (m.width_pos w.odd.pos w.odd'.pos) (m.width_le w.ordered)
  let q := axes w.odd'.pos le_rfl
  have he (m : Mode) := hn t ht s w.odd.pos w.ordered w.comparable (p m) q m
  have hm (m : Mode) : coupled ν m s (p m) q = (fun D => mixed ν m D s t) := by
    funext D x y
    exact coupled_axes ν m w.odd.pos w.ordered D x y
  have hl (m : Mode) : RowDecay ν t B (fun D => entry ν m D s t A) := by
    have hg := (he m).1
    unfold Frame.row at hg
    rw [hm] at hg
    exact hg
  refine ⟨⟨hB, fun m n hn i => (hl m).spatial n hn (m.step t • i),
    fun m n hn i => (hl m).shrink n hn (m.step t • i)⟩, ?_⟩
  intro m x y hx hy hxy _ hd z hz
  have hf := (he m).2 R w.large x y hx hy hxy hd z hz
  rw [hm] at hf
  exact hf

end StressTensor.Affine.Exchange
end
