module

public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Entropy.Notch.Choice
public import UniqueCFT.Conformal.Strict.Result

/-! Bypass a generic dilation choice at a bounded notch. Enlarge
the upper region by adjoining the local relative commutant. It lies
in every slightly enlarged upper region. The finite exterior charge
forces the enlarged algebra to be the full relative commutant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Notch

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Set
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {f : Profile} {O E : Set ℂ} {e : ℝ}

theorem cap_eq (S X : VonNeumannAlgebra H) :
    cap S.commutant X = meet S X.commutant := by
  rw [PulseWord.Algebra.cap,commutant_join,VonNeumannAlgebra.commutant_commutant]

theorem cap_part (hl : Sweep.PlanarLocal M) :
    M (O ∩ upper f 0) ≤ cap (M O).commutant (M (opening f)) := by
  rw [cap_eq]
  exact le_meet.mpr ⟨hl.isotone inter_subset_left,
    hl.locality ((disjoint_opening f).mono_left inter_subset_right)⟩

theorem Choice.rejoin (c : Choice Ω M f O) (hf : Roof f)
    (hl : Sweep.PlanarLocal M) (hs : Removable M) :
    join (cap (M O).commutant (M (opening f))) (M (opening f)) =
      (M O).commutant.commutant := by
  rw [VonNeumannAlgebra.commutant_commutant]
  refine le_antisymm (join_le.mpr ⟨?_, hl.isotone c.inside⟩)
    ((hs.split hf c.open_set c.half).trans (join_mono (cap_part hl) le_rfl))
  rw [cap_eq]
  exact (le_meet.mp le_rfl).1

abbrev expanded (M : Set ℂ → VonNeumannAlgebra H) (O : Set ℂ) (f : Profile) :=
  join (cap (M O).commutant (M (opening f))) (M (upper f 0))

theorem Choice.expand_rejoin (c : Choice Ω M f O) (hf : Roof f)
    (hl : Sweep.PlanarLocal M) (hs : Removable M) :
    join (expanded M O f) (M (opening f)) =
      (M (above 0)).commutant.commutant := by
  rw [VonNeumannAlgebra.commutant_commutant]
  refine le_antisymm (join_le.mpr ⟨join_le.mpr ⟨?_,hl.isotone (upper_half hf)⟩,
    hl.isotone (c.inside.trans c.half)⟩) ?_
  · rw [cap_eq]
    exact (le_meet.mp le_rfl).1.trans (hl.isotone c.half)
  · apply (hs.split hf (open_above _) Subset.rfl).trans
    exact join_mono ((hl.isotone inter_subset_right).trans (le_join_right _ _)) le_rfl

variable [TopologicalSpace.SeparableSpace H]

theorem Choice.expand (c : Choice Ω M f O) (hf : Roof f)
    (hl : Sweep.PlanarLocal M) (hs : Removable M) (hΩ : ‖Ω‖ = 1)
    (hc : ∀ U, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (hn : (opening f).Nonempty) (hx : (spatialGain Ω).test (M (opening f))) :
    expanded M O f = cap (M (above 0)).commutant (M (opening f)) := by
  have hp := (hc _ (c.open_set.inter (upper_open hf 0)) c.reserve).mono (cap_part hl)
  exact spatial_expand hΩ (le_join_left _ _)
    ((cap_apart _ _).join_left (hl.locality (disjoint_opening _)))
    hp (hc _ (opening_open hf) hn) hx (anti (hl.isotone c.inside)) rfl
    (c.rejoin hf hl hs) (c.expand_rejoin hf hl hs) c.finite

theorem Choice.recover (c : Choice Ω M f O) (hf : Roof f)
    (hl : Sweep.PlanarLocal M) (hs : Removable M) (ho : Outer M) (hΩ : ‖Ω‖ = 1)
    (hc : ∀ U, IsOpen U → U.Nonempty → Cyclic (M U) Ω)
    (hn : (opening f).Nonempty) (hx : (spatialGain Ω).test (M (opening f))) (he : 0 < e) :
    cap (M (above 0)).commutant (M (opening f)) ≤ M (upper f e) := by
  rw [← c.expand hf hl hs hΩ hc hn hx]
  exact join_le.mpr ⟨ho.local hs hl hf c.half c.bounded he,
    hl.isotone (upper_mono _ he.le)⟩

end UniqueCFT.Entropy.Notch
end
