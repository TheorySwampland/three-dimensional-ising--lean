module

public import StressTensor.IsingIII.RealTime.Word.Heat
public import StressTensor.IsingIII.RealTime.Transverse.Axis
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Test
public import StressTensor.Bump.Main

/-! A smeared field with positive heat on both sides, and the
left-to-right product of such fields for a finite ordered word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Pinch

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot)
open scoped Topology InnerProductSpace ComplexConjugate SchwartzMap

variable {R : WightmanFamily 2} {s t : ℝ} {n : ℕ}

def sandwich (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) (_hs : 0 < s) (ht : 0 < t) :
    GNS.space R →L[ℂ] GNS.space R :=
  (Transverse.E R s).comp (P.heated f ht)

theorem sandwich_apply (P : PointMatrix R) (f : 𝓢(Point 2, ℂ)) (hs : 0 < s) (ht : 0 < t)
    (ξ : GNS.space R) :
    sandwich P f hs ht ξ = (timeHeat R).T s (P.field f ((timeHeat R).T t ξ)) := rfl

def ordered (P : Fin n → PointMatrix R) (f : Fin n → 𝓢(Point 2, ℂ))
    {s t : Fin n → ℝ} (hs : ∀ a, 0 < s a) (ht : ∀ a, 0 < t a) :
    GNS.space R →L[ℂ] GNS.space R :=
  (List.ofFn fun a => sandwich (P a) (f a) (hs a) (ht a)).prod

theorem ordered_zero (P : Fin 0 → PointMatrix R) (f : Fin 0 → 𝓢(Point 2, ℂ))
    {s t : Fin 0 → ℝ} (hs : ∀ a, 0 < s a) (ht : ∀ a, 0 < t a) :
    ordered P f hs ht = 1 := rfl

theorem ordered_succ (P : Fin (n+1) → PointMatrix R) (f : Fin (n+1) → 𝓢(Point 2, ℂ))
    {s t : Fin (n+1) → ℝ} (hs : ∀ a, 0 < s a) (ht : ∀ a, 0 < t a) :
    ordered P f hs ht = sandwich (P 0) (f 0) (hs 0) (ht 0) *
      ordered (Fin.tail P) (Fin.tail f) (fun a => hs a.succ) (fun a => ht a.succ) := by
  rw [ordered, List.ofFn_succ, List.prod_cons]
  rfl

def window (ε : ℝ) (y : Place) : 𝓢(Point 2, ℂ) :=
  Oscillation.complexify (Bump.centered ε (join 0 y))

theorem window_apply (ε : ℝ) (y : Place) (q : Point 2) :
    window ε y q = (Bump.centered ε (join 0 y) q : ℂ) := rfl

end StressTensor.IsingIII.RealTime.Pinch
end
