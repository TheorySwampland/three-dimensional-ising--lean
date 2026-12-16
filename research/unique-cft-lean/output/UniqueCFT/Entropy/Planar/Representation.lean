module

public import UniqueCFT.Entropy.Planar.Equivalence
public import UniqueCFT.Entropy.Pulse.Net

/-! Transport of plane nets, including uniform strong-star approximation
by finite factors, to a different vacuum representation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Geometry.Wedge Filter Topology PulseWord.Algebra Sweep

variable {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (e : H ≃ₗᵢ[ℂ] K) {A B : VonNeumannAlgebra H}

def representEquiv (A : VonNeumannAlgebra H) :
    A.toStarSubalgebra ≃⋆ₐ[ℂ] (represent e A).toStarSubalgebra where
  toFun a := ⟨e.conjStarAlgEquiv a.val, represent_mem e a.property⟩
  invFun a := ⟨e.conjStarAlgEquiv.symm a.val, (mem_represent e).mp a.property⟩
  left_inv a := Subtype.ext (e.conjStarAlgEquiv.symm_apply_apply a.val)
  right_inv a := Subtype.ext (e.conjStarAlgEquiv.apply_symm_apply a.val)
  map_add' a b := Subtype.ext (map_add e.conjStarAlgEquiv a.val b.val)
  map_mul' a b := Subtype.ext (map_mul e.conjStarAlgEquiv a.val b.val)
  map_star' a := Subtype.ext (map_star e.conjStarAlgEquiv a.val)
  map_smul' z a := Subtype.ext (map_smul e.conjStarAlgEquiv z a.val)

theorem represent_factor (h : Factor A) : Factor (represent e A) := by
  obtain ⟨n, hn, ⟨f⟩⟩ := h
  exact ⟨n, hn, ⟨f.trans (representEquiv e A)⟩⟩

theorem represent_apart (h : Apart A B) : Apart (represent e A) (represent e B) := by
  rw [Apart, represent_commutant]
  exact represent_mono e h

theorem represent_join (A B : VonNeumannAlgebra H) :
    represent e (join A B) = join (represent e A) (represent e B) := by
  apply le_antisymm
  · rw [represent_le, PulseWord.Algebra.join_le, ← represent_le, ← represent_le]
    exact ⟨le_join_left _ _, le_join_right _ _⟩
  · exact PulseWord.Algebra.join_le.mpr ⟨represent_mono e (le_join_left _ _), represent_mono e (le_join_right _ _)⟩

theorem represent_matrices {ι : Type*} {l : Filter ι} {S : ι → VonNeumannAlgebra H}
    (h : Matrices l S A) : Matrices l (represent e ∘ S) (represent e A) := by
  refine ⟨fun i => represent_factor e (h.factor i), fun i => represent_mono e (h.subset i), ?_⟩
  intro x hx
  obtain ⟨x, rfl⟩ : ∃ a, e.conjStarAlgEquiv a = x := ⟨_, e.conjStarAlgEquiv.apply_symm_apply x⟩
  rw [mem_represent, StarAlgEquiv.symm_apply_apply] at hx
  obtain ⟨y, C, hy, hC, hv⟩ := h.recover x hx
  refine ⟨fun i => e.conjStarAlgEquiv (y i), C, fun i => represent_mem e (hy i), ?_, ?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hC i))
    intro v
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, e.norm_map]
    simpa only [e.symm.norm_map] using (y i).le_of_opNorm_le (hC i) (e.symm v)
  · intro v
    simp only [← map_star, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    exact ⟨(e.continuous.tendsto _).comp (hv (e.symm v)).1,
      (e.continuous.tendsto _).comp (hv (e.symm v)).2⟩

theorem represent_approximable (h : Approximable A) : Approximable (represent e A) := by
  obtain ⟨S, hS⟩ := h
  exact ⟨_, represent_matrices e hS⟩

variable {M N : Set ℂ → VonNeumannAlgebra H} {Ω : H}

theorem represent_local (h : PlanarLocal M) : PlanarLocal (represent e ∘ M) where
  isotone := (represent_mono e).comp h.isotone
  locality hd := represent_apart e (h.locality hd)
  matrix _ ho hb := represent_approximable e (h.matrix _ ho hb)

theorem represent_cover {r : ℝ} (h : CircleCover M r) : CircleCover (represent e ∘ M) r := by
  intro U ho hb z T hs
  apply (represent_le e).mpr
  apply h U ho hb z
  intro w hw
  obtain ⟨d, hd, hu, ht⟩ := hs w hw
  exact ⟨d, hd, hu, (represent_le e).mp ht⟩

theorem represent_map {f : ℂ → ℂ} (h : PlanarMap Ω M N f) :
    PlanarMap (e Ω) (represent e ∘ M) (represent e ∘ N) f := by
  obtain ⟨u, hu, hv⟩ := h
  refine ⟨moveUnitary e u, ?_, fun U ho hb => ?_⟩
  · change e (u (e.symm (e Ω))) = e Ω
    rw [e.symm_apply_apply, hu]
  · rw [Function.comp_apply, Function.comp_apply, hv U ho hb, represent_conjugate]

theorem represent_rigid (h : PlanarRigid Ω M) :
    PlanarRigid (e Ω) (represent e ∘ M) := fun a v => represent_map e (h a v)

/-- The spacetime net transferred to a unitarily equivalent realization. -/
def representNet (N : Net H) : Net K where
  alg := represent e ∘ N.alg
  mono := (represent_mono e).comp N.mono
  generate S T hS hT := by
    apply (represent_le e).mpr
    apply N.generate _ _ hS
    intro x hx
    obtain ⟨U, ho, hu, h⟩ := hT x hx
    exact ⟨U, ho, hu, (represent_le e).mp h⟩

theorem represent_planeNet (N : Net H) :
    Pulse.planeNet (representNet e N) = represent e ∘ Pulse.planeNet N := rfl

end UniqueCFT.Entropy.Planar
end
