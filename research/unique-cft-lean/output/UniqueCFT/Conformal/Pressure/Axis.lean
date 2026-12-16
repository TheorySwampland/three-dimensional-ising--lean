module

public import UniqueCFT.Entropy.Pressure.Motion
public import UniqueCFT.Entropy.Pressure.Standard
public import UniqueCFT.Conformal.Domain.Tube
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! Half-sided translations on a finite detector extension. The analytic
positive-energy continuation is applied to the physical coordinate only. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge PulseWord.Algebra PulseWord.Algebra.Amplification
open scoped InnerProductSpace ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The positive generator form computed from the contractive imaginary
axis. This definition permits infinite energy. -/
def cost (A : TubeAxis H) (x : H) : ℝ≥0∞ :=
  ⨆ u : ℝ, ⨆ _ : 0 < u, ENNReal.ofReal
    ((‖x‖ ^ 2 - (⟪x, A.act (vertical u) x⟫_ℂ).re) / u)

def copyAxis (n : ℕ) (A : TubeAxis H) : TubeAxis (Aux n H) where
  act z := diag (Fin n) (A.act z)
  upper x := by
    constructor
    · exact (differentiableOn_piLp 2).mpr fun i => (A.upper (x i)).hol
    · exact (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => H)).symm.continuous.comp_continuousOn
        (continuousOn_pi.mpr fun i => (A.upper (x i)).cont)
    · intro z hz
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (A.contract hz (x i)) _

def liftAxis (n : ℕ) (A : TubeAxis H) : TubeAxis (Carrier n H) :=
  copyAxis n (copyAxis n A)

theorem liftAxis_apply {n : ℕ} (A : TubeAxis H) (z : ℂ) (x : Carrier n H)
    (i j : Fin n) : (liftAxis n A).act z x i j = A.act z (x i j) := rfl

theorem liftAxis_real {A : TubeAxis H} {U : Flow (Motion H)}
    (h : ∀ t : ℝ, ∀ x, A.act t x = U t x) (n : ℕ) (t : ℝ) (x : Carrier n H) :
    (liftAxis n A).act t x = liftFlow n U t x :=
  PiLp.ext fun i => PiLp.ext fun j => h t (x i j)

variable [CompleteSpace H]

/-- A positive-energy group translating an algebra into itself for
nonnegative times. The sign convention uses the upper half-plane. -/
structure HST (M : VonNeumannAlgebra H) (Ω : H) (U : Flow (Motion H)) (A : TubeAxis H) : Prop where
  unit : ‖Ω‖ = 1
  cyclic : Cyclic M Ω
  dual : Cyclic M.commutant Ω
  fix : ∀ t : ℝ, U t Ω = Ω
  positive : ∀ t : ℝ, ∀ x, A.act t x = U t x
  half : ∀ t : ℝ, 0 ≤ t → conjugate (U t) M ≤ M

theorem HST.continuous {M : VonNeumannAlgebra H} {Ω : H}
    {U : Flow (Motion H)} {A : TubeAxis H} (h : HST M Ω U A) (x : H) :
    Continuous (fun t => U t x) := by
  simp_rw [← h.positive]
  exact (A.upper x).cont.comp_continuous Complex.continuous_ofReal (fun _ => by simp)

end UniqueCFT.Entropy.Pressure
end
