module

public import UniqueCFT.Entropy.TypeI.Annulus
public import UniqueCFT.Entropy.Planar.Representation

/-! Transport a complete matrix system and an annular split through
a Hilbert-space identification. Only open plane windows are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.TypeI

open Filter
open scoped Topology

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open PulseWord.Algebra Planar Set

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A B : VonNeumannAlgebra H} {M : Set ℂ → VonNeumannAlgebra H}

def Units.move (u : Units H ι) (v : H ≃ₗᵢ[ℂ] K) : Units K ι where
  e i j := v.conjStarAlgEquiv (u.e i j)
  mul i j k := by rw [← map_mul,u.mul]
  zero i j k l h := by rw [← map_mul,u.zero _ _ _ _ h,map_zero]
  adj i j := by rw [← map_star,u.adj]
  total x := by
    have h := (u.total (v.symm x)).mapL v.toContinuousLinearEquiv.toContinuousLinearMap
    change HasSum (fun i => v (u.e i i (v.symm x))) (v (v.symm x)) at h
    rw [v.apply_symm_apply] at h
    exact h

theorem Units.invariant_move (u : Units H ι) (v : H ≃ₗᵢ[ℂ] K) (x : K →L[ℂ] K) :
    (u.move v).Invariant x ↔ u.Invariant (v.conjStarAlgEquiv.symm x) := by
  unfold Invariant move Commute SemiconjBy
  dsimp only
  constructor
  · intro h i j
    have he := congrArg v.conjStarAlgEquiv.symm (h i j)
    simpa only [map_mul,StarAlgEquiv.symm_apply_apply] using he
  · intro h i j
    have he := congrArg v.conjStarAlgEquiv (h i j)
    simpa only [map_mul,StarAlgEquiv.apply_symm_apply] using he

def Split.move (s : Split A B) (v : H ≃ₗᵢ[ℂ] K) :
    Split (represent v A) (represent v B) where
  Index := s.Index
  units := s.units.move v
  inner x hx := (s.units.invariant_move v x).mpr (s.inner _ ((mem_represent v).mp hx))
  outer x hx := (mem_represent v).mpr (s.outer _ ((s.units.invariant_move v x).mp hx))

theorem AnnularSplit.move (h : AnnularSplit M) (v : H ≃ₗᵢ[ℂ] K) :
    AnnularSplit (represent v ∘ M) := by
  intro A U D W ho hu hd hw
  obtain ⟨Q,⟨s⟩,he⟩ := h ho hu hd hw
  refine ⟨_,⟨s.move v⟩,?_⟩
  simpa only [Function.comp_apply,represent_join,represent_commutant] using represent_mono v he

theorem AnnularSplit.congr (h : AnnularSplit M) {M' : Set ℂ → VonNeumannAlgebra H}
    (he : ∀ U, IsOpen U → M U = M' U) : AnnularSplit M' := by
  intro A U D W ho hu hd hw
  obtain ⟨Q,hs,ht⟩ := h ho hu hd hw
  rw [he _ hw.isOpen] at hs
  rw [he _ (ho.sdiff isClosed_closure),he _ hd.isOpen] at ht
  exact ⟨Q,hs,ht⟩

end UniqueCFT.Entropy.TypeI
end
