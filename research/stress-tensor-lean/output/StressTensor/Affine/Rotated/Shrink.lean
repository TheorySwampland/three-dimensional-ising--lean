module

public import StressTensor.Affine.Rotated.Cut
public import StressTensor.Affine.Rotated.Include
public import StressTensor.Affine.Bound
public import StressTensor.Affine.Locality.Estimate

/-! Restriction of a one-cell priority order for a rotated observation.
The averaged spin-space estimate is applied before centering, so the
same exterior mask is used for both estimates. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated.Frame

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Observation (L2Bound averageIncrement averageIncrement_sub cellIncrement)
open Exchange (restrictMask average_restrict)
open Locality (Setting Valid Change Restricts Shrink Window)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped NNRat

variable {s : ℕ} (f : Frame s) {ν : CriticalState} {A : Tensor} {x : Site}
    {D E : Finset Site} {L l N B : ℝ}

def setting (ν : CriticalState) (D : Finset Site) (x : Site) (P : Finset (f.Label D x)) :
    Setting D := ⟨strength ν s, visible D (f.label D x) P⟩

theorem setting_valid (hs : 0 < s) (P : Finset (f.Label D x)) :
    Valid ν s 1 1 (f.setting ν D x P) := by
  obtain ⟨ha,hb,hc⟩ := strength_valid (D := D) ν hs le_rfl le_rfl
  exact ⟨ha,hb,hc⟩

theorem setting_change (hs : 0 < s) (P : Finset (f.Label D x)) :
    Change (f.setting ν D x P) (f.setting ν D x (insert (f.origin D x) P)) x s := by
  intro i hi
  have hn : f.label D x i ≠ f.origin D x :=
    fun h => by have := f.origin_radius hs x i h; omega
  exact ⟨rfl,by simp [setting,visible,hn]⟩

theorem setting_restrict (h : E ⊆ D) (P : Finset (f.Label D x)) :
    Restricts (f.setting ν D x P)
      (f.setting ν E x (restrictMask (f.labelEmbedding h x) P)) h :=
  fun i => ⟨rfl, f.visible_restrict h x P i⟩

theorem shrink (hs : 0 < s) (hb : Shrink ν A s 1 1 N B) (h : E ⊆ D)
    (hL : Window D x L) (hl : Window E x l) (hr : (s:ℝ) ≤ l) (hu : l ≤ L) :
    L2Bound ν.val.toMeasure
      (fun σ => f.anchored ν D x A σ - f.anchored ν E x A σ) (B * (l/s)^(-N)) := by
  let p := f.labelEmbedding h x
  let Y (P : Finset (f.Label D x)) := (f.setting ν D x P).read ν (velocity A x)
  let Z (P : Finset (f.Label E x)) := (f.setting ν E x P).read ν (velocity A x)
  let F := Y - (fun P => Z (restrictMask p P))
  have hh : L2Bound ν.val.toMeasure (averageIncrement F (f.origin D x)) (B * (l/s)^(-N)) := by
    apply average_bound
    intro P _
    have hw := hb D E h x L l hr hu hL hl _ _ _ _
      (f.setting_valid hs P) (f.setting_valid hs (insert (f.origin D x) P))
      (f.setting_change hs P) (f.setting_restrict h P)
      (f.setting_restrict h (insert (f.origin D x) P))
    refine hw.congr (.of_forall fun σ => ?_)
    simp only [F,Y,Z,p,cellIncrement,Pi.sub_apply]
    ring
  unfold F at hh
  rw [averageIncrement_sub] at hh
  have he : averageIncrement (fun P => Z (restrictMask p P)) (f.origin D x) =
      averageIncrement Z (f.origin E x) := average_restrict p Z (f.origin E x)
  rw [he] at hh
  have hc : L2Bound ν.val.toMeasure
      (uncentered ν D (strength ν s) (velocity A x) 0 (f.label D x) (f.origin D x) -
        uncentered ν E (strength ν s) (velocity A x) 0 (f.label E x) (f.origin E x))
      (B * (l/s)^(-N)) := hh
  refine (center_bound hc).congr (.of_forall fun σ => ?_)
  simp only [anchored,Affine.cell, Pi.sub_apply]
  rw [integral_sub ((uncentered_local _ _ _ _ _ _ _).integrable ν.val)
    ((uncentered_local _ _ _ _ _ _ _).integrable ν.val)]
  ring

end StressTensor.Affine.Rotated.Frame
end
