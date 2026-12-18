module

public import StressTensor.Affine.Rotated.Order
public import StressTensor.Affine.Rotated.Shift
public import StressTensor.Affine.Exchange.Motion

/-! At common detector strength the exact finite-domain difference of
the rotated and axial readouts is a two-center sum. This uses the
actual spin law and both priority averages at every odd lattice scale. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Sharp (amplitude)
open Exchange (Reading Widths pairing motion weight)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le latticeRadius)
open IsingI.Harnack (radius_symm)
open scoped BigOperators

variable {s : ℕ} (f : Frame s) (ν : CriticalState) (A : Tensor) (ρ : RealTest)
    {R : ℝ} {D T : Finset Site} {o x : Site}

theorem offset_inside (w : Widths R s s) (p : f.Offset) : p.val ∈ outerBox R := by
  have hr := w.small
  exact mem_box_iff_latticeRadius_le.mpr
    ((f.index_radius w.odd.pos p.val ((f.mem_offsets w.odd.pos _).mp p.property)).trans
      (Nat.le_floor (by linarith [w.pos])))

theorem footprint_inside (w : Widths R s s) (hx : x ∈ f.footprint (outerBox R)) :
    x ∈ box ⌊R/3⌋₊ := by
  obtain ⟨⟨p,j⟩,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨i,hi,he⟩ := f.occupied_center w.odd.pos (f.occupied_of_mem (f.offset_inside w p)) j
  have hb : (latticeRadius (i - f.center (outerBox R) p.val j):ℝ) ≤ s :=
    by exact_mod_cast f.index_radius w.odd.pos _ he
  have ht := Exchange.triangle_zero (f.center (outerBox R) p.val j) i
  rw [radius_symm _ i] at ht
  change f.center (outerBox R) p.val j ∈ box ⌊R/3⌋₊
  exact Exchange.mem_of_radius (by
    have hR := w.pos
    linarith only [ht, hb, w.small, Exchange.radius_of_mem (by positivity) hi,hR])

theorem anchored_relabel (hs : 0 < s) (ho : f.Occupied D o) (j : f.Label D o) :
    Affine.cell ν D (strength ν s) (velocity A (f.center D o j)) 0 (f.label D o) j =
      f.anchored ν D (f.center D o j) A := by
  have h : Covariance ν D D (strength ν s) (strength ν s)
      (velocity A (f.center D o j)) (velocity A (f.center D o j))
      0 0 id (LinearIsometryEquiv.refl ℝ _) := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  funext σ
  unfold anchored
  rw [← f.anchor_origin hs ho j]
  refine h.centered (f.label D o) _ (f.anchor hs ho j) ?_ j σ
  intro P w
  rw [f.anchor_visible hs ho j]
  rfl

def full (R : ℝ) (G : Reading) :=
  probe ν ρ R s G (fun i => f.anchored ν (outerBox R) i A)

theorem full_expected (w : Widths R s s)
    (hi : ∀ p ∈ tsupport (ρ : QFTInfra.Foundation.Point 2 → ℝ), ‖p‖ < 1/8) (G : Reading) :
    f.full ν A ρ R G = f.expected ν (outerBox R) (motion ρ A R) G (amplitude ν s) := by
  let F (x : Site) := weight ρ R x * pairing ν (f.anchored ν (outerBox R) x A) G
  have hh : ∑ x ∈ innerBox R, F x = ∑ x ∈ f.footprint (outerBox R), F x := by
    refine Finset.sum_subset ((inner_subset w.pos).trans (f.footprint_subset _ w.odd.pos)) ?_
    intro x _ hx
    unfold F Exchange.weight
    rw [not_ne_iff.mp (mt (support_inner w.pos hi) hx), zero_mul]
  change (s:ℝ)^(-3:ℝ) * ∑ x ∈ innerBox R, F x = _
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, hh, ← f.footprint_average _ w.odd.pos,
    expected]
  refine Finset.expect_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => ?_
  let D := outerBox R
  let x := f.center D p.val j
  have he := cell_smul ν D (strength ν s) (velocity A x) 0 (f.label D p.val)
    (weight ρ R x) j
  rw [smul_zero, f.anchored_relabel ν A w.odd.pos (f.occupied_of_mem (f.offset_inside w p))] at he
  exact ((congrArg (fun Z => pairing ν Z G) he).trans (Exchange.pairing_smul ν _ _ _)).symm

def term (R : ℝ) (G : Reading) (x y : Site) :=
  f.discrepancy ν (outerBox R) (motion ρ A R) G (amplitude ν s) x y

theorem full_sub (w : Widths R s s)
    (hi : ∀ p ∈ tsupport (ρ : QFTInfra.Foundation.Point 2 → ℝ), ‖p‖ < 1/8)
    {G : Reading} (hg : SpinLocal T G) :
    f.full ν A ρ R G - Affine.full ν ρ A R s G =
      f.average (outerBox R) (f.term ν A ρ R G) := by
  rw [f.full_expected ν A ρ w hi,
    Exchange.full_expected ν A w.pos w.odd.pos w.small hi]
  exact f.grid_order ν _ _ _ _ w.odd.pos (f.offset_inside w)
    (Exchange.offset_mem w.pos w.small) hg

end StressTensor.Affine.Rotated.Frame
end
