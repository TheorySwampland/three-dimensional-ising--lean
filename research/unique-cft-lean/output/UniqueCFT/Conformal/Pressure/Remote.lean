module

public import UniqueCFT.Conformal.Pressure.Rectangle
public import UniqueCFT.Lattice.Planar.Notch.Outer
public import UniqueCFT.Lattice.Planar.Horizontal
public import UniqueCFT.Lattice.PressureExterior

/-!
# Physical separated windows for the full rail exhaustion

Every truncation, including the initial one, is controlled by a
translated rectangle. Disk identification recovers both the planar
duality and the exterior detector estimate from the lattice.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open MeasureTheory Coupling Geometry.Wedge Geometry.Pulse PulseWord.Algebra
open UniqueCFT.Modular.Inclusion Planar Metric TopologicalSpace Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {G : Ground H} {K : Kinematics G}
    {μ : FieldLaw} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {b L : ℝ}
    (C : CutData K.system) (r : UniqueCFT.Transfer.Realization ν p a μ)
    (D : Records μ) (e : Space globalGerm μ.toMeasure ≃ₗᵢ[ℂ] H)
    (he : e (Planar.vacuum globalGerm μ.toMeasure) = G.vacuum)
    (hd : ∀ z : ℂ, ∀ d : ℝ, 0 < d →
      G.net.alg (develop (ball z d)) = represent e (D.net (ball z d)))

include C r he hd

theorem separated_remote (s : Rails b L) (n : ℕ) :
    SeparatedWindow G (truncateRail (G.net.alg s.lower) (G.net.alg (remote b n))) := by
  have hΩ : ‖G.vacuum‖ = 1 := by rw [← he,e.norm_map,norm_vacuum]
  obtain ⟨x,y,ℓ,t,c,hy,hℓ,ht,hz⟩ := Pulse.truncateRail_localized C
    (D.propagates (ν := ν) r.limit e hd C.covariant)
    (D.horizontal_removal (ν := ν) r.limit e hd) s n
  obtain ⟨_,_,h⟩ := StripWindow.exists_exterior_bound r D e he hd
  refine SeparatedWindow.of_rectangle K hΩ (D.plane_local (ν := ν) r.limit e hd) ?_
    h c hy hℓ ht hz
  rw [D.represent_planeNet_eq (ν := ν) r.limit e hd]
  exact D.notch_outer (ν := ν) r.limit e

theorem WindowRoom.of_rooms (w : RailRoom C b L)
    (hp : ∀ {i j : Rails.GuardedPair b L}, i ≤ j → ∀ x, LocalRoom G
      (G.net.alg i.val.lower) j.val.g x) : WindowRoom C b L where
  toRailRoom := w
  plain := hp
  boxes i := Eventually.of_forall (separated_remote C r D e he hd i.val)

end UniqueCFT.Entropy.Pressure
end
