module

public import UniqueCFT.Entropy.WordVacuum
public import UniqueCFT.Entropy.Contact.Motion

/-! # Unitary covariance of the spatial tests at a pulse cut -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {X : VonNeumannAlgebra H}

theorem Cyclic.conjugate (h : Cyclic X Ω) (u : Motion H) :
    Cyclic (Geometry.Wedge.conjugate u X) (u Ω) := by
  intro y
  have he := image_closure_subset_closure_image u.continuous
    (Set.mem_image_of_mem u (h (u.symm y)))
  rw [u.apply_symm_apply] at he
  apply closure_mono _ he
  rintro _ ⟨_, ⟨f, rfl⟩, rfl⟩
  refine ⟨⟨_, conjugate_mem u f.property⟩, ?_⟩
  exact (LinearIsometryEquiv.conjStarAlgEquiv_apply_apply u f.val (u Ω)).trans
    (by rw [u.symm_apply_apply])

theorem Matrices.conjugate {ι : Type*} {l : Filter ι} {S : ι → VonNeumannAlgebra H}
    (h : Matrices l S X) (u : Motion H) :
    Matrices l (fun i => Geometry.Wedge.conjugate u (S i)) (Geometry.Wedge.conjugate u X) := by
  refine ⟨fun i => (h.factor i).conjugate u, fun i => conjugate_mono u (h.subset i), ?_⟩
  intro x hx
  obtain ⟨x, rfl⟩ : ∃ a, u.conjStarAlgEquiv a = x := ⟨_, u.conjStarAlgEquiv.apply_symm_apply x⟩
  rw [mem_conjugate, StarAlgEquiv.symm_apply_apply] at hx
  obtain ⟨y, K, hy, hk, hv⟩ := h.recover x hx
  refine ⟨fun i => u.conjStarAlgEquiv (y i), K, fun i => conjugate_mem u (hy i), ?_, ?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hk i))
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, u.norm_map]
    simpa only [u.symm.norm_map] using (y i).le_of_opNorm_le (hk i) (u.symm v)
  · intro v
    simp only [← map_star, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact ⟨(u.continuous.tendsto _).comp (hv (u.symm v)).1,
      (u.continuous.tendsto _).comp (hv (u.symm v)).2⟩

def Interior.conjugate (p : Interior Ω X) (u : Motion H) :
    Interior (u Ω) (Geometry.Wedge.conjugate u X) where
  seq i := Geometry.Wedge.conjugate u (p.seq i)
  matrix := p.matrix.conjugate u
  exterior := by rw [conjugate_commutant]; exact p.exterior.conjugate u
  reserve i := by
    obtain ⟨L, hl, hs, hv⟩ := p.reserve i
    exact ⟨_, conjugate_mono u hl, hs.conjugate u, hv.conjugate u⟩

theorem spatial_test_conjugate (u : Motion H) (h : (spatialGain Ω).test X) :
    (spatialGain (u Ω)).test (conjugate u X) := by
  change Factor X ∨ Nonempty (Interior Ω X) at h
  rcases h with hf | hp
  · exact Or.inl (hf.conjugate u)
  · exact Or.inr (hp.map fun p => p.conjugate u)

theorem spatial_info_conjugate (u : Motion H) (hΩ : ‖Ω‖ = 1)
    (L D R : VonNeumannAlgebra H) :
    (spatialGain (u Ω)).info (conjugate u L) (conjugate u D) (conjugate u R) =
      (spatialGain Ω).info L D R := by
  have h := chargeAt_conjugate u hΩ D (join D L) R
  rw [conjugate_join] at h
  exact h

end UniqueCFT.Entropy.PulseWord.Algebra
end
