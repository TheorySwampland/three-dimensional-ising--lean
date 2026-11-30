module

public import NonzeroQFT.SpectralPacketActual

/-! The undisturbed polynomial in its own signed permutation orbit. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open OsterwalderSchraderAxiom

/-- The cubic identity label preserves every probe. -/
def CubicLabel.identity : CubicLabel := (Equiv.refl _, fun _ => false)

@[simp] theorem CubicLabel.identity_pointEquiv (x : Point 2) : CubicLabel.identity.pointEquiv x = x := by
  ext i
  simp [CubicLabel.identity]

@[simp] theorem CubicLabel.identity_orbitFamily {k : ℕ} {n : Fin k → ℕ}
    (f : (i : Fin k) → Fin (n i) → RealTest) (i : Fin k) (j : Fin (n i)) :
    CubicLabel.orbitFamily f CubicLabel.identity i j = f i j := by
  ext x
  simp [CubicLabel.orbitFamily]

/-- The diagonal quadratic form of one orbit label selects precisely its diagonal entry. -/
theorem packetMatrixQuadratic_single {G X : Type*} [Fintype G] [DecidableEq G]
    (K : ℝ → X → G → G → ℂ) (g : G) (t : ℝ) (y : X) :
    packetMatrixQuadratic K (Pi.single g 1) t y = K t y g g := by
  unfold packetMatrixQuadratic
  rw [Fintype.sum_eq_single g]
  · rw [Fintype.sum_eq_single g]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  · intro i hi
    simp [Pi.single_eq_of_ne hi]

/-- At the identity orbit label the left permutation in the matrix recovers exactly
the reflected original polynomial, including for a polynomial of mixed degree. -/
theorem cubicPacket_identity_pair (μ : FieldLaw) (m : FieldMirror) (r : CubicLabel)
    (hr : ∀ x : Point 2, r.pointEquiv x = m.reflect x)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ) (f : (i : Fin k) → Fin (n i) → RealTest)
    (x : Point 2) :
    spectralPacketCorrelation μ c (CubicLabel.orbitFamily f) x
      (r.orbitLabelEquiv CubicLabel.identity) CubicLabel.identity =
    mirrorPolynomialPair μ c (fun i j => shiftProbe x (f i j)) (fun i j => m.reflectTest (f i j)) := by
  unfold spectralPacketCorrelation
  have href (i : Fin k) (j : Fin (n i)) :=
    CubicLabel.reflectTest_orbitFamily r m hr f CubicLabel.identity i j
  simp only [CubicLabel.identity_orbitFamily] at href ⊢
  exact congrArg (mirrorPolynomialPair μ c _) (funext fun i => funext fun j => (href i j).symm)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
