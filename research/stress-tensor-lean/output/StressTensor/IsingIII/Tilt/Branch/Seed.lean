module

public import StressTensor.IsingIII.Tilt.Tube.Action
public import StressTensor.IsingIII.Tilt.Boost.Main
public import StressTensor.IsingIII.Tilt.Order.Main

/-! A small positive rotation first enters a strict chamber. Starting
slightly inside that chamber, an entire short arc stays inside. This
gives a complex open seed for the identity theorem, even at equal times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTInfra.Foundation.Tube QFTInfra.WickRotationReconstruction
open OPE.Buffered.Tube (point branchValue chamber Compatible chamber_open chamber_convex
  chamber_wick branchValue_holomorphic reorder_differentiable)

variable {n : ℕ} {X : Config 2 n} {v : Circle} {π : Equiv.Perm (Fin n)}

theorem vertical (v : Circle) (t : ℝ) (X : Config 2 n) :
    move v ((t : ℂ) * Complex.I) (wickRotate X) = wickRotate (rotate v t ∘ X) :=
  path_wick v t X

theorem inward (hX : Function.Injective X) (hp : ∀ i, 0 < X i 0) :
    ∃ (v : Circle) (π : Equiv.Perm (Fin n)), Compatible X π ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        wickRotate (rotate v t ∘ X) ∈ chamber π := by
  obtain ⟨v, π, hπ, ht⟩ := ordered_tilt hX hp
  obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht
  refine ⟨v, π, hπ, δ, hδ, ?_⟩
  intro t ht ht'
  obtain ⟨ha, hb⟩ := hd (show t ∈ Set.Ioo (0 : ℝ) δ from ⟨ht, ht'⟩)
  apply chamber_wick
  · intro i
    obtain ⟨j, rfl⟩ := π.surjective i
    exact (ha j).trans_eq (rotate_time v t (X (π j))).symm
  simpa only [Function.comp_apply, rotate_time] using hb

theorem arc_seed {δ θ : ℝ} (hθ : 0 < θ) (hd : θ < δ)
    (ht : ∀ t : ℝ, 0 < t → t < δ → wickRotate (rotate v t ∘ X) ∈ chamber π)
    {U : Set (ComplexConfig 2 n)} (hU : U ∈ 𝓝 (wickRotate X)) :
    ∃ Z ∈ U ∩ chamber π, ∀ t ∈ Set.Icc (0 : ℝ) θ,
      move v ((t : ℂ) * Complex.I) Z ∈ chamber π := by
  have hc : Continuous (fun s => wickRotate (rotate v s ∘ X)) :=
    (UniqueCFT.Tube.wickLinear n).continuous.comp
      (continuous_pi fun i => rotate_continuous v (X i))
  have he : rotate v 0 ∘ X = X := funext fun i => rotate_zero v (X i)
  have hm : ∀ᶠ s : ℝ in 𝓝 0, wickRotate (rotate v s ∘ X) ∈ U :=
    (hc.tendsto 0).eventually (show ∀ᶠ Z in 𝓝 (wickRotate (rotate v 0 ∘ X)), Z ∈ U by
      rw [he]; exact hU)
  obtain ⟨s, hs, hu⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (sub_pos.mpr hd))).and (hm.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨_, ⟨hu, ht s hs.1 (hs.2.trans (sub_lt_self _ hθ))⟩, ?_⟩
  intro t h
  rw [vertical, ← Function.comp_assoc,
    show rotate v t ∘ rotate v s = rotate v (t+s) from
      funext fun x => (rotate_add v t s x).symm]
  exact ht _ (add_pos_of_nonneg_of_pos h.1 hs.1)
    ((add_le_add_left h.2 s).trans_lt (by rw [add_comm]; exact lt_sub_iff_add_lt.mp hs.2))

end StressTensor.IsingIII.Tilt
end
