module

public import UniqueCFT.Lattice.Report.Profile.NearMove
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Finite
public import UniqueCFT.Lattice.Report.Arc.Far.Spectrum

/-! Subtracting a finite set of energy channels before or after
rescaling gives the same lattice remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile Filter Set
open Arc.Far (Spectrum)
open Rigidity.Profile.Short (Nodes gapGrid back fixed free binary difference scale level zone)
open scoped TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000

variable {B H Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [AddCommGroup H] [Module ℝ H]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {V : Option ι → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {b : ℕ} {L : Local B Y →ₗ[B] Mark B H} {D : Mark B H →ₗ[ℝ] Z}
    {A : ∀ j, V j ≃L[ℝ] V j} {J : ∀ j, V j →ₗ[ℝ] Local B Y}
    {E : ℝ → Type} [∀ e, AddCommGroup (E e)] [∀ e, Module ℝ (E e)]
    {U : ∀ e, Local B Y →ₗ[B] Mark B (E e)}
    {M : ∀ e, Mark B (E e) →ₗ[B] Local B Y}

def remnant (L : Local B Y →ₗ[B] Mark B H) (D : Mark B H →ₗ[ℝ] Z)
    (U : ∀ e, Local B Y →ₗ[B] Mark B (E e)) (M : ∀ e, Mark B (E e) →ₗ[B] Local B Y)
    (T : Finset ℝ) (i : ι) (z : Nodes ι) (J : Option ι → Local B Y) :=
  D (L (prod B Y (outside i z J)
    (shiftA B Y (placeGrid z (some i)) (center i z J - ∑ e ∈ T, M e (U e (center i z J))))))

variable {W : ℝ → ι → Type} [∀ e i, NormedAddCommGroup (W e i)] [∀ e i, NormedSpace ℝ (W e i)]
    [∀ e i, FiniteDimensional ℝ (W e i)] [∀ e i, CompleteSpace (W e i)]
    {X : ∀ e i, W e i ≃L[ℝ] W e i}
    {P : ∀ e i, W e i →ₗ[ℝ] Local B Y}

theorem near_difference
    (i : ι) {π : ∀ e, Mark B (E e) →ₗ[ℝ] W e i}
    (hK : Scheme (V := ContinuousMultilinearMap ℝ V Z) b (separation (Option ι))
      (manyCoupling A (.refl ℝ Z)) (fun z => many L D J z))
    (hT : ∀ e, Scheme (V := ContinuousMultilinearMap ℝ (W e) Z) b (separation ι)
      (manyCoupling (X e) (.refl ℝ Z)) (fun z => many L D (P e) z))
    (hG : ∀ e, Scheme (V := V (some i) →L[ℝ] V none →L[ℝ] W e i) b
      (Rigidity.Profile.radial (Fin 3)) (coupling (A (some i)) (A none) (X e i))
      (table (U e) (π e) (J (some i)) (J none)))
    (hm : ∀ e x, P e i (π e x) = M e x)
    (v : ∀ j, V j) (u : ∀ e j, W e j)
    (ha : ∀ e j, j ≠ i → ∀ n, P e j (back (X e j) n (u e j)) = travel A J v n (some j))
    (T : Finset ℝ) (n : ℕ) (z : Nodes ι) :
    difference (W := fun e => W e i) (fixed hK v)
      (fun e => free (hT e) (u e) i) (fun e => binary (hG e) (v (some i)) (v none)) T i n z =
      remnant L D U M T i z (travel A J v n) := by
  rw [difference,near_primary,remnant]
  simp only [map_sub,map_sum]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun e _ =>
    near_merge i (hT e) (hG e) v (u e) (hm e) (ha e) n z)

end UniqueCFT.Report.Profile
end
