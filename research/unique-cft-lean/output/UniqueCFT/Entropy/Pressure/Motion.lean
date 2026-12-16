module

public import UniqueCFT.Entropy.Pressure.Model
public import UniqueCFT.Geometry.Wedge.Flow

/-! The amplified translations act on the physical coordinate, leaving
both finite detector indices untouched. All cuts use the same motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open PulseWord.Algebra PulseWord.Algebra.Amplification Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ}

/-- Action on a single finite amplification. -/
def copyMotion (n : ℕ) (U : Motion H) : Motion (Aux n H) :=
  LinearIsometryEquiv.piLpCongrRight 2 (fun _ => U)

/-- Action on the two finite indices and the physical space. -/
def move (n : ℕ) (U : Motion H) : Motion (Carrier n H) :=
  copyMotion n (copyMotion n U)

theorem move_apply (U : Motion H) (x : Carrier n H) (i j : Fin n) :
    move n U x i j = U (x i j) := rfl

def liftFlow (n : ℕ) (U : Flow (Motion H)) : Flow (Motion (Carrier n H)) where
  atTime t := move n (U t)
  add s t := by rw [U.add]; rfl

theorem liftFlow_apply (U : Flow (Motion H)) (t : ℝ) (x : Carrier n H) (i j : Fin n) :
    liftFlow n U t x i j = U t (x i j) := rfl

theorem continuous_copyMotion {α : Type*} [TopologicalSpace α] {U : α → Motion H}
    (h : ∀ x, Continuous (fun t => U t x)) (x : Aux n H) :
    Continuous (fun t => copyMotion n (U t) x) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.continuous.comp
    (continuous_pi fun i => h (x i))

theorem continuous_liftFlow {U : Flow (Motion H)} (h : ∀ x, Continuous (fun t => U t x))
    (x : Carrier n H) : Continuous (fun t => liftFlow n U t x) :=
  continuous_copyMotion (U := fun t => copyMotion n (U t)) (continuous_copyMotion h) x

variable [CompleteSpace H] {F : VonNeumannAlgebra H} {Ω : H}

theorem move_reference (e : Chart F n) {U : Motion H} (h : U Ω = Ω) :
    move n U (reference e Ω) = reference e Ω := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  rw [move_apply, reference_apply]
  change U ((Real.sqrt (e.spectrum.weights Ω i) : ℂ) • put i Ω j) =
    (Real.sqrt (e.spectrum.weights Ω i) : ℂ) • put i Ω j
  rw [map_smul, put_apply]
  split <;> simp only [h, map_zero]

variable [NeZero n]

theorem conjugate_lift (n : ℕ) [NeZero n] (U : Motion H) (P : VonNeumannAlgebra H) :
    conjugate (copyMotion n U) (lift (Fin n) P) = lift (Fin n) (conjugate U P) := by
  apply VonNeumannAlgebra.ext
  intro X
  rw [mem_conjugate, mem_lift, mem_lift]
  constructor
  · rintro ⟨Y,hY,he⟩
    refine ⟨U.conjStarAlgEquiv Y, conjugate_mem U hY, ?_⟩
    exact (copyMotion n U).conjStarAlgEquiv.eq_symm_apply.mp he
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨U.conjStarAlgEquiv.symm Y, hY, rfl⟩

theorem conjugate_ancilla (n : ℕ) [NeZero n] (U : Motion H) :
    conjugate (copyMotion n U) (ancilla (Fin n) H) = ancilla (Fin n) H := by
  have he : conjugate U (full H) = full H := by
    apply VonNeumannAlgebra.ext
    exact fun _ => Iff.rfl
  rw [ancilla, ← conjugate_commutant, conjugate_lift, he]

theorem conjugate_algebra (n : ℕ) [NeZero n] (U : Motion H) (P : VonNeumannAlgebra H) :
    conjugate (move n U) (algebra n P) = algebra n (conjugate U P) := by
  rw [move, algebra, algebra, ampli, ampli, conjugate_join, conjugate_lift,
    conjugate_lift, conjugate_ancilla]

end UniqueCFT.Entropy.Pressure
end
