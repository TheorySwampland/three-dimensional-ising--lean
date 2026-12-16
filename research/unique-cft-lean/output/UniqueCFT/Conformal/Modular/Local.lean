module

public import UniqueCFT.Conformal.Modular.Covariance
public import UniqueCFT.Conformal.Modular.Resolution
public import UniqueCFT.Conformal.Domain.GraphLinear

/-! Vacuum pairs of an algebra and its commutant satisfy the one-sided
exponential estimates. The action interface uses the original complex
operators restricted to real scalars. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Diamond Diamond.Domain Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Real restrictions of the bounded operators in a concrete algebra. -/
def realFamily (N : VonNeumannAlgebra E) : Set (E →L[ℝ] E) :=
  {Y | ∃ A ∈ N, Y = A.restrictScalars ℝ}

/-- The bounded vacuum orbit, as a complex linear space. -/
def complexOrbit (N : VonNeumannAlgebra E) (Ω : E) : Submodule ℂ E where
  carrier := {x | ∃ A ∈ N, A Ω = x}
  zero_mem' := ⟨0, zero_mem N, rfl⟩
  add_mem' := by
    rintro _ _ ⟨A,hA,rfl⟩ ⟨B,hB,rfl⟩
    exact ⟨A+B, add_mem hA hB, rfl⟩
  smul_mem' := by
    rintro c _ ⟨A,hA,rfl⟩
    exact ⟨c • A, N.toStarSubalgebra.smul_mem hA c, rfl⟩

/-- The pairs needed for the edge estimates. -/
def vacuumPairs (N : VonNeumannAlgebra E) (Ω : E) : Set (E × E) :=
  {u | ∃ A ∈ N, u = (A Ω, star A Ω)}

variable {M : VonNeumannAlgebra E} {Ω : E}

theorem local_edge (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    EdgeBound (minus (standard h h')) (vacuumPairs M Ω) := by
  constructor
  rintro _ ⟨A, hA, rfl⟩
  exact (local_graph h h' hA).minus_bound

theorem commutant_edge (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    EdgeBound (plus (standard h h')) (vacuumPairs M.commutant Ω) := by
  constructor
  rintro _ ⟨A, hA, rfl⟩
  exact (commutant_graph h h' hA).plus_bound

/-- Conjugation of the algebra by its modular group gives stability of
the actual commutant, with no restriction to an invariant subfamily. -/
theorem stable_commutant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : ∀ t, conjugate (unitary (standard h h') t) M = M) :
    Stable (standard h h') (realFamily M.commutant) := by
  rintro _ ⟨A,hA,rfl⟩ t
  let U := unitary (standard h h') (-t)
  have he : conjugate U M.commutant = M.commutant := by
    rw [← conjugate_commutant, ha]
  have hB : U.conjStarAlgEquiv A ∈ conjugate U M.commutant := by
    rw [mem_conjugate, StarAlgEquiv.symm_apply_apply]
    exact hA
  rw [he] at hB
  refine ⟨_, hB, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change motion (standard h h') (-t) (A (motion (standard h h') t x)) =
    motion (standard h h') (-t) (A (motion (standard h h') (- -t) x))
  rw [neg_neg]

/-- Assemble the modular group and the vacuum commutant as a modular
action whenever the modular algebra equality is available. -/
def localAction (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : ∀ t, conjugate (unitary (standard h h') t) M = M) : ModularAction E :=
  action (S := standard h h') (vacuum_mem M Ω)
    (commutant_le M Ω (vacuum_mem M.commutant Ω)) (stable_commutant h h' ha)

def localResolution (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : ∀ t, conjugate (unitary (standard h h') t) M = M) :
    Resolution (localAction h h' ha) :=
  resolution (S := standard h h') (vacuum_mem M Ω)
    (commutant_le M Ω (vacuum_mem M.commutant Ω)) (stable_commutant h h' ha)

def localSplit (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : ∀ t, conjugate (unitary (standard h h') t) M = M) :
    Split (localResolution h h' ha) :=
  split (S := standard h h') (vacuum_mem M Ω)
    (commutant_le M Ω (vacuum_mem M.commutant Ω)) (stable_commutant h h' ha)

def localComplexAction (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (ha : ∀ t, conjugate (unitary (standard h h') t) M = M) :
    ComplexAction (localAction h h' ha) where
  linear t c x := (motion (standard h h') t).map_smul c x
  orbit := complexOrbit M.commutant Ω
  orbit_iff x := by
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact ⟨_, ⟨A,hA,rfl⟩, rfl⟩
    · rintro ⟨_, ⟨A,hA,rfl⟩, rfl⟩
      exact ⟨A,hA,rfl⟩

end UniqueCFT.Modular
end
