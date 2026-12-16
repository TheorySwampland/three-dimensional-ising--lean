module

public import UniqueCFT.Lattice.Observation.Gibbs
public import UniqueCFT.Observation.MixtureReplica

/-!
# One pinned terminal in an arbitrary common field

The spin at a terminal has either sign with positive probability. A
Gaussian update of the free sites adds the usual field to the conditional
law, including when a sensor happens to read the pinned spin.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Observation

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (J : V → V → ℝ) (h : V → ℝ) (x : V) (b : Bool)

/-- Unnormalized Gibbs weight with terminal spin b. -/
def pinMass (σ : V → Bool) : ℝ := if σ x = b then DSS.mass J h σ else 0

/-- Pinned partition sum in counting normalization. -/
def pinPart : ℝ := ∑ σ, pinMass J h x b σ

/-- The probability of the prescribed terminal spin. -/
def pinProb : ℝ := pinPart J h x b / DSS.part J h

/-- The conditional law on full spin configurations. -/
def pinnedLaw (σ : V → Bool) : ℝ := pinMass J h x b σ / pinPart J h x b

omit [DecidableEq V] in
theorem pinMass_nonneg (σ : V → Bool) : 0 ≤ pinMass J h x b σ := by
  unfold pinMass
  split
  · exact (DSS.mass_pos _ _ _).le
  · exact le_rfl

theorem pinPart_pos : 0 < pinPart J h x b :=
  Finset.sum_pos' (fun σ _ => pinMass_nonneg J h x b σ)
    ⟨fun _ => b, Finset.mem_univ _, by
      simpa only [pinMass, ↓reduceIte] using DSS.mass_pos J h (fun _ => b)⟩

theorem pinProb_pos : 0 < pinProb J h x b :=
  div_pos (pinPart_pos J h x b) (DSS.part_pos J h)

theorem pinnedLaw_nonneg (σ : V → Bool) : 0 ≤ pinnedLaw J h x b σ :=
  div_nonneg (pinMass_nonneg J h x b σ) (pinPart_pos J h x b).le

theorem pinnedLaw_sum : ∑ σ, pinnedLaw J h x b σ = 1 := by
  unfold pinnedLaw
  rw [← Finset.sum_div]
  exact div_self (pinPart_pos J h x b).ne'

theorem pinPart_add : pinPart J h x true + pinPart J h x false = DSS.part J h := by
  have he : DSS.part J h = ∑ σ, DSS.mass J h σ := by unfold DSS.part; congr! 2
  rw [he, pinPart, pinPart, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => by cases h' : σ x <;> simp [pinMass, h']

theorem pinProb_add : pinProb J h x true + pinProb J h x false = 1 := by
  rw [pinProb, pinProb, ← add_div, pinPart_add, div_self (DSS.part_pos J h).ne']

theorem pinProb_mul_pinnedLaw (σ : V → Bool) :
    pinProb J h x b * pinnedLaw J h x b σ =
      if σ x = b then Gibbs.prior J h σ else 0 := by
  rw [pinProb, pinnedLaw, div_mul_eq_mul_div, mul_div_cancel₀ _ (pinPart_pos J h x b).ne']
  simp [pinMass, Gibbs.prior, ite_div]

theorem pinnedLaw_add (σ : V → Bool) :
    pinProb J h x true * pinnedLaw J h x true σ +
    pinProb J h x false * pinnedLaw J h x false σ = Gibbs.prior J h σ := by
  rw [pinProb_mul_pinnedLaw, pinProb_mul_pinnedLaw]
  cases σ x <;> simp

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ι → V) {v : ι → E}

theorem pinnedLaw_mul_kernel (hv : Signal.Orthogonal v) (y : E) (σ : V → Bool) :
    pinnedLaw J h x b σ * Gaussian.kernel (Signal.linear v (Gibbs.spin r) σ) y =
      pinMass J (h + Gibbs.field r v y) x b σ /
        (pinPart J h x b * Real.exp ((∑ i, ‖v i‖ ^ 2) / 2)) := by
  rw [pinnedLaw, hv.kernel_linear (Gibbs.spin r) (Gibbs.spin_sq r), div_mul_div_comm]
  by_cases hσ : σ x = b
  · simp only [pinMass, hσ, ↓reduceIte, DSS.mass_field_add, Gibbs.field_spin_sum]
  · simp [pinMass, hσ]

theorem pinnedLaw_density (hv : Signal.Orthogonal v) (y : E) :
    Mixture.density (pinnedLaw J h x b) (Signal.linear v (Gibbs.spin r)) y =
      pinPart J (h + Gibbs.field r v y) x b /
        (pinPart J h x b * Real.exp ((∑ i, ‖v i‖ ^ 2) / 2)) := by
  simp only [Mixture.density, pinnedLaw_mul_kernel J h x b r hv, ← Finset.sum_div]
  rfl

theorem pinnedLaw_posterior (hv : Signal.Orthogonal v) (y : E) :
    Mixture.posterior (pinnedLaw J h x b) (Signal.linear v (Gibbs.spin r)) y =
      pinnedLaw J (h + Gibbs.field r v y) x b := by
  funext σ
  rw [Mixture.posterior, pinnedLaw_mul_kernel J h x b r hv,
    pinnedLaw_density J h x b r hv, pinnedLaw]
  exact div_div_div_cancel_right₀ (mul_pos (pinPart_pos J h x b) (Real.exp_pos _)).ne' _ _

end UniqueCFT.Erasure

end
